#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""EEMT web interface: upload a DEM, submit a solar or EEMT job, follow it, download
its results.

The app is built by :func:`create_app` from a :class:`settings.Settings` and an
:class:`containers.workflow_manager.ExecutionBackend`; importing this module has no
side effects. ``python app.py`` (and ``uvicorn --factory app:app_from_env``) build
both from the environment; ``EEMT_BACKEND`` picks the Docker CLI backend (default)
or the Kubernetes Job backend.

A job's status comes only from the workflow's exit status (0 = completed, anything
else = failed). Its output is written to ``results/<job>/eemt-job.log``; lines of the
form ``::eemt-progress:: {"stage": ..., "done": n, "total": m}`` update the progress
bar and nothing else in the output is interpreted.
"""

from __future__ import annotations

import asyncio
import json
import logging
import math
import os
import secrets
import shutil
import stat
import tempfile
import time
import unicodedata
import zipfile
from collections.abc import AsyncIterator, Container, Mapping
from concurrent.futures import ThreadPoolExecutor
from contextlib import asynccontextmanager, suppress
from dataclasses import dataclass, field
from datetime import UTC, datetime
from pathlib import Path
from typing import Annotated, Any, BinaryIO

import uvicorn
from cleanup_jobs import cleanup
from containers.kubernetes_backend import SERVICE_ACCOUNT_DIR, kubernetes_backend
from containers.workflow_manager import (
    BackendError,
    ExecutionBackend,
    JobSpec,
    docker_backend,
)
from fastapi import Depends, FastAPI, Form, HTTPException, Request
from fastapi.responses import (
    FileResponse,
    HTMLResponse,
    JSONResponse,
    PlainTextResponse,
)
from fastapi.staticfiles import StaticFiles
from fastapi.templating import Jinja2Templates
from settings import EEMT_VERSION, Settings
from store import ACTIVE, JobStatus, JobStore, is_id, new_id

logger = logging.getLogger("eemt.web")

HERE = Path(__file__).resolve().parent
PROGRESS_PREFIX = "::eemt-progress::"
JOB_LOG = "eemt-job.log"
# First bytes of a TIFF / BigTIFF, little- and big-endian.
TIFF_MAGIC = (b"II*\x00", b"MM\x00*", b"II+\x00", b"MM\x00+")
# After a cancel whose stop failed: first and longest wait between further stops.
CANCEL_RETRY_SECONDS = (1.0, 30.0)
# Results ZIPs built at once (GET /api/jobs/{id}/results needs no token): each
# build writes a temporary copy of a job's results and deflates it on a thread of
# its own pool; one build per job at a time, later requests await it.
ZIP_WORKERS = 2
# Start-up reconciliation that could not list or stop the leftover containers is
# retried in the background: first and longest wait between attempts.
RECONCILE_RETRY_SECONDS = (1.0, 60.0)


@dataclass
class _Run:
    """A job this process follows, and whether its container was stopped."""

    task: asyncio.Task[None] | None = None
    stop_requested: asyncio.Event = field(default_factory=asyncio.Event)
    stopped: bool = False
    exited: bool = False


def parse_progress(line: str) -> int | None:
    """Percent done from one ``::eemt-progress::`` line, else None.

    Kept below 100 while the job runs: only exit status 0 completes a job.
    """
    if not line.startswith(PROGRESS_PREFIX):
        return None
    try:
        event = json.loads(line[len(PROGRESS_PREFIX) :])
        done, total = int(event["done"]), int(event["total"])
    except (ValueError, KeyError, TypeError):
        return None
    if total <= 0 or not 0 <= done <= total:
        return None
    return min(99, done * 100 // total)


# Ranges accepted by POST /api/submit-job (the same as the eemt-workflow CLI).
STEP_MINUTES_RANGE = (1.0, 60.0)
# Default Linke turbidity (SDR-069, approved by the owner): 1.9 everywhere, as the
# eemt-workflow CLI (src/eemt_workflow/cli.py LINKE_DEFAULT).
LINKE_DEFAULT = 1.9
# Valid Linke turbidity, [1, 8] (SDR-069 A; the eemt-workflow --linke range).
LINKE_RANGE = (1.0, 8.0)
MAX_THREADS = 512
FIRST_DAYMET_YEAR = 1980


def validate_parameters(
    workflow_type: str,
    step_minutes: float,
    linke: float,
    albedo: float,
    num_threads: int,
    start_year: int | None,
    end_year: int | None,
) -> list[str]:
    """Problems with the submitted parameters (empty when they are valid)."""
    problems = []
    if workflow_type not in ("solar", "eemt"):
        problems.append("workflow_type must be 'solar' or 'eemt'")
    for name, value in (
        ("step_minutes", step_minutes),
        ("linke_value", linke),
        ("albedo_value", albedo),
    ):
        if not math.isfinite(value):
            problems.append(f"{name} must be a finite number")
    lo, hi = STEP_MINUTES_RANGE
    if math.isfinite(step_minutes) and not lo <= step_minutes <= hi:
        problems.append(f"time step must be {lo:g}-{hi:g} minutes")
    lo, hi = LINKE_RANGE
    if math.isfinite(linke) and not lo <= linke <= hi:
        problems.append(f"linke_value must be in [{lo:g}, {hi:g}]")
    if math.isfinite(albedo) and not 0 <= albedo <= 1:
        problems.append("albedo_value must be in [0, 1]")
    if not 1 <= num_threads <= MAX_THREADS:
        problems.append(f"num_threads must be 1-{MAX_THREADS}")
    if workflow_type == "eemt":
        last = datetime.now(UTC).year - 1
        if start_year is None or end_year is None:
            problems.append("eemt jobs need start_year and end_year")
        elif not FIRST_DAYMET_YEAR <= start_year <= end_year <= last:
            problems.append(
                f"years must satisfy {FIRST_DAYMET_YEAR} <= start_year <= end_year "
                f"<= {last} (Daymet)"
            )
    return problems


# Uploaded file names are display-only (the file is stored as <upload id>.tif), but they
# are stored and shown back, so they are reduced to a plain name server-side as well.
UPLOAD_NAME_MAX = 255
UPLOAD_NAME_DEFAULT = "upload.tif"


def display_name(raw: str | None) -> str:
    """A client-supplied upload file name reduced to a safe display name.

    Keeps the last path component (after ``/`` or ``\\``), drops control and format
    characters (Unicode categories Cc, Cf, Cs, Co, Cn: NUL, newlines, bidi overrides,
    ...), trims surrounding white space and caps the length at UPLOAD_NAME_MAX
    characters. Falls back to "upload.tif" when nothing usable is left.
    """
    name = (raw or "").replace("\\", "/").rsplit("/", 1)[-1]
    name = "".join(c for c in name if not unicodedata.category(c).startswith("C"))
    name = name.strip()[:UPLOAD_NAME_MAX].strip()
    if name in ("", ".", ".."):
        return UPLOAD_NAME_DEFAULT
    return name


# A job's output directory is writable by its workflow container, so anything in
# it may be a symlink or a FIFO planted there. Files in it are opened only with
# O_NOFOLLOW (and O_NONBLOCK, so a FIFO cannot block) and used only when they are
# regular files: the unauthenticated log and results endpoints never read through
# a link to the API token, the database or anything else outside the job.
_NOFOLLOW = os.O_NOFOLLOW | os.O_NONBLOCK


def _open_regular(path: Path) -> tuple[BinaryIO, os.stat_result] | None:
    """``path`` opened for reading if it is a regular file (never via a symlink)."""
    try:
        fd = os.open(path, os.O_RDONLY | _NOFOLLOW)
    except OSError:
        return None
    st = os.fstat(fd)
    if not stat.S_ISREG(st.st_mode):
        os.close(fd)
        return None
    return os.fdopen(fd, "rb"), st


def _create_log(path: Path) -> BinaryIO:
    """Create the job log before the container starts (fails if anything exists)."""
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | _NOFOLLOW, 0o644)
    return os.fdopen(fd, "ab")


# GET /api/jobs/{id}/logs is unauthenticated and polled by the page: it returns at
# most LOG_TAIL_MAX lines and LOG_TAIL_MAX_BYTES bytes, and tail <= 0 means the
# default. Only the end of the log is read, so the cost does not grow with the log.
LOG_TAIL_DEFAULT = 50
LOG_TAIL_MAX = 5000
LOG_TAIL_MAX_BYTES = 1 << 20
_TAIL_BLOCK = 64 * 1024


def _tail(path: Path, lines: int) -> str:
    """The last ``lines`` lines of the log (see LOG_TAIL_* for the limits).

    Blocks are read backwards from the end until more than ``lines`` newlines,
    the start of the file, or LOG_TAIL_MAX_BYTES are reached. Only whole lines
    are returned: when the read stopped inside a line, that cut first line
    (which may begin inside a multi-byte character) is dropped. The one
    exception is a single line longer than LOG_TAIL_MAX_BYTES: then its last
    LOG_TAIL_MAX_BYTES bytes are returned (an undecodable first character is
    replaced by U+FFFD).
    """
    if lines <= 0:
        lines = LOG_TAIL_DEFAULT
    lines = min(lines, LOG_TAIL_MAX)
    opened = _open_regular(path)
    if opened is None:
        return ""
    fh, st = opened
    with fh:
        end = pos = st.st_size
        blocks: list[bytes] = []
        newlines = 0
        while pos > 0 and newlines <= lines and end - pos < LOG_TAIL_MAX_BYTES:
            size = min(_TAIL_BLOCK, pos, LOG_TAIL_MAX_BYTES - (end - pos))
            pos -= size
            fh.seek(pos)
            block = fh.read(size)
            blocks.append(block)
            newlines += block.count(b"\n")
    data = b"".join(reversed(blocks))
    if pos > 0:  # the read began inside a line: drop that cut line
        cut = data.find(b"\n")
        if cut >= 0:
            data = data[cut + 1 :]
    return "".join(data.decode("utf-8", errors="replace").splitlines(True)[-lines:])


def _dir_zip(src: Path, dest: Path) -> None:
    """Write the regular files under ``src`` as a ZIP to ``dest`` atomically (temp
    file + rename). Symlinks (to files or directories), FIFOs and other special
    files are left out."""
    fd, tmp = tempfile.mkstemp(dir=dest.parent, prefix=f".{dest.name}.", suffix=".tmp")
    os.close(fd)
    try:
        with zipfile.ZipFile(tmp, "w", zipfile.ZIP_DEFLATED) as zf:
            # os.walk does not descend into symlinked directories.
            for root, dirs, files in os.walk(src):
                dirs.sort()
                for name in sorted(files):
                    path = Path(root, name)
                    opened = _open_regular(path)
                    if opened is None:
                        continue
                    fh, st = opened
                    with fh:
                        stamp = time.localtime(max(st.st_mtime, 315532800))[:6]
                        info = zipfile.ZipInfo(
                            path.relative_to(src).as_posix(), date_time=stamp
                        )
                        info.compress_type = zipfile.ZIP_DEFLATED
                        info.external_attr = (st.st_mode & 0o777) << 16
                        with zf.open(info, "w") as out:
                            shutil.copyfileobj(fh, out, 1024 * 1024)
        os.replace(tmp, dest)
    except BaseException:
        Path(tmp).unlink(missing_ok=True)
        raise


def load_or_create_token(path: Path) -> str:
    """Read the API token from ``path``, creating it (mode 0600) on first use.

    The token itself is never logged or printed; only the file name is.
    """
    try:
        fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
    except FileExistsError:
        token = path.read_text(encoding="utf-8").strip()
        if not token:
            raise RuntimeError(f"API token file {path} is empty") from None
        if path.stat().st_mode & 0o077:
            path.chmod(0o600)
        return token
    token = secrets.token_urlsafe(32)
    try:
        os.fchmod(fd, 0o600)
        os.write(fd, (token + "\n").encode())
    finally:
        os.close(fd)
    logger.info("Generated an API token in %s (mode 0600)", path)
    return token


def reconcile(
    store: JobStore,
    backend: ExecutionBackend,
    earlier: set[str],
    ours: Container[str] = (),
) -> bool:
    """Stop and remove the containers an earlier process left; True when done.

    ``earlier`` holds the jobs of earlier processes whose container is not yet
    known to be gone (``container_gone = 0`` at start-up); each one is marked
    gone, and dropped from the set, once its container is removed or is not
    listed at all. Jobs in ``ours`` were started by this process and are never
    touched. The backend lists only containers carrying this instance's eemt
    labels, so nothing else on the daemon or in the namespace is touched.
    False (try again later) if the backend could not be listed or a leftover
    container could not be stopped.
    """
    try:
        listed = set(backend.list_jobs())
    except BackendError as exc:
        logger.warning("could not list leftover job containers: %s", exc)
        return False
    complete = True
    for job_id in sorted(listed):
        if job_id in ours:
            continue
        try:
            backend.cancel(job_id)
            backend.remove(job_id)
        except BackendError as exc:
            logger.warning("could not remove leftover container of %s: %s", job_id, exc)
            complete = False
            continue
        if job_id in earlier:
            store.mark_container_gone(job_id)
            earlier.discard(job_id)
    for job_id in sorted(earlier - listed):
        store.mark_container_gone(job_id)  # no container left
        earlier.discard(job_id)
    return complete


def create_app(settings: Settings, backend: ExecutionBackend) -> FastAPI:
    """Build the web app: data directories, database, start-up reconciliation."""
    store = JobStore(settings.db_path)
    for d in (settings.data_dir, settings.uploads_dir, settings.results_dir):
        d.mkdir(parents=True, exist_ok=True)
    store.init()
    # No job of an earlier process can still be followed: its active rows fail,
    # and its leftover containers are stopped (retried in the background).
    interrupted = store.fail_interrupted()
    if interrupted:
        logger.warning("%d job(s) interrupted by a restart", len(interrupted))
    earlier = set(store.unconfirmed_ids())
    # Jobs started by this process (added before their container is created).
    started: set[str] = set()
    reconciled = reconcile(store, backend, earlier, started)
    if settings.api_token:
        token = settings.api_token
        logger.info("API token taken from EEMT_API_TOKEN")
    else:
        token = load_or_create_token(settings.token_file)
        logger.info("API token is in %s", settings.token_file)
    expected = token.encode()

    def require_token(request: Request) -> None:
        """Destructive endpoints: ``Authorization: Bearer <token>``."""
        scheme, _, given = request.headers.get("authorization", "").partition(" ")
        if scheme.lower() != "bearer" or not secrets.compare_digest(
            given.strip().encode(), expected
        ):
            raise HTTPException(
                status_code=401,
                detail="API token required (Authorization: Bearer <token>)",
                headers={"WWW-Authenticate": "Bearer"},
            )

    authorized = [Depends(require_token)]

    async def keep_reconciling() -> None:
        delay, longest = RECONCILE_RETRY_SECONDS
        while True:
            await asyncio.sleep(delay)
            delay = min(delay * 2, longest)
            if await asyncio.to_thread(reconcile, store, backend, earlier, started):
                logger.info("leftover job containers of an earlier process removed")
                app.state.reconciled = True
                return

    @asynccontextmanager
    async def lifespan(app: FastAPI) -> AsyncIterator[None]:
        retry = None if reconciled else asyncio.create_task(keep_reconciling())
        try:
            yield
        finally:
            if retry is not None:
                retry.cancel()
                with suppress(asyncio.CancelledError):
                    await retry

    app = FastAPI(
        title="EEMT Workflow Service", version=EEMT_VERSION, lifespan=lifespan
    )
    app.state.reconciled = reconciled
    app.state.settings = settings
    app.state.store = store
    app.state.backend = backend
    app.state.tasks = set()
    # Jobs this process follows, until their container is removed.
    runs: dict[str, _Run] = {}
    app.state.runs = runs

    @app.middleware("http")
    async def security_headers(request: Request, call_next: Any) -> Any:
        response = await call_next(request)
        # Uploaded and logged text must never be sniffed into HTML or script.
        response.headers["X-Content-Type-Options"] = "nosniff"
        response.headers["Referrer-Policy"] = "same-origin"
        return response

    # /health is the liveness probe: it gets a thread of its own, so a default
    # executor busy with backend calls, uploads or file work cannot delay it.
    health_pool = ThreadPoolExecutor(max_workers=1, thread_name_prefix="eemt-health")
    app.state.health_pool = health_pool
    zip_pool = ThreadPoolExecutor(
        max_workers=ZIP_WORKERS, thread_name_prefix="eemt-zip"
    )
    # job id -> the build of its results ZIP in progress.
    zip_builds: dict[str, asyncio.Future[None]] = {}
    app.state.zip_builds = zip_builds
    # Jobs whose files are being deleted: no new download or build starts.
    deleting: set[str] = set()

    templates = Jinja2Templates(directory=HERE / "templates")
    app.mount("/static", StaticFiles(directory=HERE / "static"), name="static")

    def upload_path(upload_id: str) -> Path:
        return settings.uploads_dir / f"{upload_id}.tif"

    def results_path(job_id: str) -> Path:
        return settings.results_dir / job_id

    def zip_path(job_id: str) -> Path:
        return settings.results_dir / f"{job_id}.zip"

    async def build_zip(job_id: str, src: Path, dest: Path) -> None:
        """Build the job's results ZIP, or await the build already running."""
        build = zip_builds.get(job_id)
        if build is None:
            loop = asyncio.get_running_loop()
            build = loop.run_in_executor(zip_pool, _dir_zip, src, dest)
            zip_builds[job_id] = build

            def forget(done: asyncio.Future[None]) -> None:
                if zip_builds.get(job_id) is done:
                    del zip_builds[job_id]

            build.add_done_callback(forget)
        # A client that goes away does not cancel the build others await.
        await asyncio.shield(build)

    def get_job_or_404(job_id: str) -> dict[str, Any]:
        job = store.get(job_id) if is_id(job_id) else None
        if job is None:
            raise HTTPException(status_code=404, detail="Job not found")
        return job

    # --- job execution -----------------------------------------------------------

    async def try_stop(job_id: str, run: _Run) -> str:
        """One attempt to stop the job's container; the error text if it failed."""
        try:
            if await asyncio.to_thread(backend.cancel, job_id):
                run.stopped = True
        except BackendError as exc:
            logger.warning("job %s: stopping its container failed: %s", job_id, exc)
            return str(exc)
        return ""

    async def keep_stopping(job_id: str, run: _Run) -> None:
        """Once a cancel is requested, retry the stop with back-off until it
        succeeds. run_job cancels this task when the container has exited."""
        await run.stop_requested.wait()
        delay, longest = CANCEL_RETRY_SECONDS
        while not run.stopped:
            await asyncio.sleep(delay)
            delay = min(delay * 2, longest)
            await try_stop(job_id, run)

    async def run_job(spec: JobSpec, run: _Run) -> None:
        job_id = spec.job_id

        def no_container() -> None:
            store.mark_container_gone(job_id)
            run.exited = True

        if not store.mark_running(job_id):
            no_container()
            return  # cancelled before it started
        try:
            # Created before the container exists, so it cannot be a planted link.
            log = _create_log(spec.output_dir / JOB_LOG)
        except OSError as exc:
            no_container()
            store.finish(
                job_id, JobStatus.FAILED, error=f"cannot create the log: {exc}"
            )
            return
        try:
            await asyncio.to_thread(backend.submit, spec)
        except Exception as exc:
            log.close()
            if isinstance(exc, BackendError):
                error = str(exc)
            else:  # pragma: no cover - defensive
                logger.exception("job %s: submit failed", job_id)
                error = f"submit failed: {exc}"
            store.finish(job_id, JobStatus.FAILED, error=error)
            # A submit that failed late (a `docker run` timeout, a lost reply to
            # the Kubernetes create) may have started the container: the job is
            # marked gone only once the backend confirms the removal.
            await remove_until_gone(job_id)
            run.exited = True
            return
        stopper = asyncio.create_task(keep_stopping(job_id, run))
        try:
            job = store.get(job_id)
            if job is not None and job["status"] == JobStatus.CANCELLED:
                # Cancelled while the container was being created: stop it now.
                await try_stop(job_id, run)
                run.stop_requested.set()
            with log:
                async for line in backend.follow(job_id):
                    log.write((line + "\n").encode("utf-8", errors="replace"))
                    log.flush()
                    progress = parse_progress(line)
                    if progress is not None:
                        store.set_progress(job_id, progress)
            code = await backend.wait(job_id)
            store.mark_container_gone(job_id)
            run.exited = True
            if code == 0:
                store.finish(job_id, JobStatus.COMPLETED, exit_code=0)
            else:
                store.finish(
                    job_id,
                    JobStatus.FAILED,
                    exit_code=code,
                    error=f"workflow exited with status {code}",
                )
        except Exception as exc:
            logger.exception("job %s: monitoring failed", job_id)
            store.finish(job_id, JobStatus.FAILED, error=f"monitoring failed: {exc}")
        finally:
            log.close()
            stopper.cancel()
            await remove_until_gone(job_id)

    async def remove_until_gone(job_id: str) -> None:
        """Remove the job's container (or Job), retried with back-off until the
        backend confirms it is gone (a cancelled Kubernetes pod may still be
        terminating); only then is the row's container marked gone. Until
        then the job stays in ``runs`` and DELETE answers 409."""
        delay, longest = CANCEL_RETRY_SECONDS
        while True:
            try:
                await asyncio.to_thread(backend.remove, job_id)
            except Exception as exc:
                logger.warning("job %s: its container is not gone yet: %s", job_id, exc)
            else:
                store.mark_container_gone(job_id)
                return
            await asyncio.sleep(delay)
            delay = min(delay * 2, longest)

    def start(spec: JobSpec) -> None:
        started.add(spec.job_id)
        run = _Run()
        runs[spec.job_id] = run
        run.task = task = asyncio.create_task(run_job(spec, run))
        app.state.tasks.add(task)

        def done(t: asyncio.Task[None]) -> None:
            app.state.tasks.discard(t)
            runs.pop(spec.job_id, None)

        task.add_done_callback(done)

    # --- pages -------------------------------------------------------------------

    @app.get("/", response_class=HTMLResponse)
    async def home(request: Request) -> HTMLResponse:
        return templates.TemplateResponse(request, "index.html")

    @app.get("/monitor", response_class=HTMLResponse)
    async def monitor(request: Request) -> HTMLResponse:
        return templates.TemplateResponse(request, "monitor.html")

    @app.get("/health")
    async def health() -> dict[str, str]:
        ok = await asyncio.get_running_loop().run_in_executor(
            health_pool,
            lambda: (
                store.writable()
                and all(
                    os.access(d, os.W_OK)
                    for d in (settings.uploads_dir, settings.results_dir)
                )
            ),
        )
        if not ok:
            raise HTTPException(
                status_code=503, detail="database or data directory not writable"
            )
        return {"status": "healthy"}

    # --- uploads -----------------------------------------------------------------

    @app.post("/api/upload-file", dependencies=authorized)
    async def upload_file(request: Request) -> dict[str, Any]:
        """Store the request body as a new upload; the file name is display-only.

        The body is streamed to disk; more than EEMT_MAX_UPLOAD_MB is refused with
        413 (up front from Content-Length, else as soon as the limit is passed).
        The file must start with a TIFF or BigTIFF signature.
        """
        limit = settings.max_upload_bytes
        too_large = HTTPException(
            status_code=413, detail=f"Upload larger than {settings.max_upload_mb} MiB"
        )
        declared = request.headers.get("content-length", "")
        if declared.isdigit() and int(declared) > limit:
            raise too_large
        original = display_name(request.query_params.get("filename"))
        upload_id = new_id()
        dest = upload_path(upload_id)
        part = dest.with_suffix(".part")
        size = 0
        head = b""
        try:
            with part.open("wb") as fh:
                async for chunk in request.stream():
                    size += len(chunk)
                    if size > limit:
                        raise too_large
                    if len(head) < 4:
                        head += chunk[: 4 - len(head)]
                    await asyncio.to_thread(fh.write, chunk)
            if head not in TIFF_MAGIC:
                raise HTTPException(
                    status_code=400, detail="Not a GeoTIFF (no TIFF signature)"
                )
            os.replace(part, dest)
        finally:
            part.unlink(missing_ok=True)
        store.add_upload(upload_id, original, size)
        return {"upload_id": upload_id, "original_name": original, "size": size}

    # --- jobs ----------------------------------------------------------------------

    @app.post("/api/submit-job", dependencies=authorized)
    async def submit_job(
        workflow_type: Annotated[str, Form()],
        upload_id: Annotated[str, Form()],
        step_minutes: Annotated[float, Form()] = 15.0,
        step: Annotated[str | None, Form()] = None,
        linke_value: Annotated[float, Form()] = LINKE_DEFAULT,
        albedo_value: Annotated[float, Form()] = 0.2,
        num_threads: Annotated[int, Form()] = 4,
        start_year: Annotated[int | None, Form()] = None,
        end_year: Annotated[int | None, Form()] = None,
    ) -> dict[str, str]:
        if step is not None:
            # Older clients sent minutes as `step`, which reached r.sun as hours.
            raise HTTPException(
                status_code=422,
                detail=[
                    "the time step field is step_minutes (minutes, 1-60); "
                    "step is no longer accepted"
                ],
            )
        problems = validate_parameters(
            workflow_type,
            step_minutes,
            linke_value,
            albedo_value,
            num_threads,
            start_year,
            end_year,
        )
        if problems:
            raise HTTPException(status_code=422, detail=problems)
        upload = store.get_upload(upload_id) if is_id(upload_id) else None
        if upload is None or not upload_path(upload_id).is_file():
            raise HTTPException(
                status_code=400, detail="Unknown upload_id; upload a DEM first"
            )
        parameters: dict[str, Any] = {
            "step_minutes": step_minutes,
            "linke_value": linke_value,
            "albedo_value": albedo_value,
            "num_threads": num_threads,
        }
        if workflow_type == "eemt":
            parameters["start_year"] = start_year
            parameters["end_year"] = end_year
        job_id = store.create_job(
            workflow_type,
            parameters,
            upload_id=upload_id,
            dem_name=upload["original_name"],
        )
        out = results_path(job_id)
        out.mkdir(parents=True, exist_ok=True)
        spec = JobSpec(
            job_id=job_id,
            workflow=workflow_type,
            dem_path=upload_path(upload_id),
            output_dir=out,
            step_minutes=step_minutes,
            linke=linke_value,
            albedo=albedo_value,
            num_threads=num_threads,
            start_year=parameters.get("start_year"),
            end_year=parameters.get("end_year"),
        )
        start(spec)
        return {"job_id": job_id, "status": JobStatus.PENDING}

    @app.get("/api/jobs")
    async def list_jobs(
        status: str | None = None, limit: int | None = None
    ) -> list[dict[str, Any]]:
        return store.list(status=status, limit=limit)

    @app.get("/api/jobs/{job_id}")
    async def get_job(job_id: str) -> dict[str, Any]:
        return get_job_or_404(job_id)

    @app.get("/api/jobs/{job_id}/logs", response_class=PlainTextResponse)
    async def job_logs(job_id: str, tail: int = LOG_TAIL_DEFAULT) -> PlainTextResponse:
        get_job_or_404(job_id)
        text = await asyncio.to_thread(_tail, results_path(job_id) / JOB_LOG, tail)
        return PlainTextResponse(text)

    @app.get("/api/jobs/{job_id}/results")
    async def download_results(job_id: str) -> FileResponse:
        job = get_job_or_404(job_id)
        if job["status"] != JobStatus.COMPLETED:
            raise HTTPException(status_code=409, detail="Job not completed")
        src = results_path(job_id)
        not_found = HTTPException(status_code=404, detail="Results not found")
        if job_id in deleting or not src.is_dir():
            raise not_found
        dest = zip_path(job_id)
        if not dest.is_file():
            await build_zip(job_id, src, dest)
            if job_id in deleting or not dest.is_file():
                raise not_found  # deleted while it was being built
        return FileResponse(
            dest, media_type="application/zip", filename=f"eemt_results_{job_id}.zip"
        )

    @app.post("/api/jobs/{job_id}/cancel", dependencies=authorized)
    async def cancel_job(job_id: str) -> JSONResponse:
        """Mark the job cancelled, then stop its container. The status is set
        first, so the container's exit (143) can no longer complete or fail it.

        If the stop fails the answer is 502, the server keeps retrying the stop
        while the container runs, and cancel may be sent again until it stopped.
        """
        get_job_or_404(job_id)
        run = runs.get(job_id)
        if not store.cancel(job_id):
            job = store.get(job_id)
            retry = (
                job is not None
                and job["status"] == JobStatus.CANCELLED
                and run is not None
                and not run.stopped
                and not run.exited
            )
            if not retry:
                raise HTTPException(status_code=409, detail="Job is not active")
        if run is None:
            run = _Run()  # not followed here: nothing retries the stop
        error = await try_stop(job_id, run)
        run.stop_requested.set()
        body = {"status": JobStatus.CANCELLED, "container_stopped": str(run.stopped)}
        if error:
            body["detail"] = (
                f"Job cancelled, but stopping its container failed ({error}); "
                "the server keeps trying"
            )
            return JSONResponse(body, status_code=502)
        return JSONResponse(body)

    @app.delete("/api/jobs/{job_id}", dependencies=authorized)
    async def delete_job(job_id: str) -> dict[str, str]:
        job = get_job_or_404(job_id)
        if job["status"] in ACTIVE:
            raise HTTPException(
                status_code=409, detail="Job is active; cancel it first"
            )
        run = runs.get(job_id)
        if (run is not None and not run.exited) or not job["container_gone"]:
            # Cancelled (or failed by a restart), but its container may still be
            # writing the results.
            raise HTTPException(
                status_code=409,
                detail="The job's container has not stopped yet; try again later",
            )
        if job_id in deleting:
            raise HTTPException(status_code=409, detail="Job is being deleted")
        deleting.add(job_id)
        try:
            # A ZIP build in progress would write the archive after it was
            # removed: let it finish first (no new one starts meanwhile).
            build = zip_builds.get(job_id)
            if build is not None:
                await asyncio.wait([build])
            # Files first, the row last: a failure leaves the job listed and
            # retryable.
            await asyncio.to_thread(shutil.rmtree, results_path(job_id), True)
            zip_path(job_id).unlink(missing_ok=True)
            if results_path(job_id).exists():
                raise HTTPException(
                    status_code=500, detail="Could not delete the results"
                )
            upload_id = job.get("upload_id")
            if (
                upload_id
                and is_id(upload_id)
                and not store.upload_in_use(upload_id, besides=job_id)
            ):
                upload_path(upload_id).unlink(missing_ok=True)
                store.delete_upload(upload_id)
            store.delete(job_id)
        finally:
            deleting.discard(job_id)
        return {"status": "deleted", "job_id": job_id}

    @app.post("/api/cleanup", dependencies=authorized)
    async def cleanup_jobs(
        success_retention_days: float = 7,
        failed_retention_hours: float = 12,
        dry_run: bool = True,
    ) -> dict[str, Any]:
        """Retention clean-up (same function as cleanup_jobs.py); dry run by default."""
        if success_retention_days < 0 or failed_retention_hours < 0:
            raise HTTPException(status_code=400, detail="retention must be >= 0")
        report = await asyncio.to_thread(
            cleanup,
            settings,
            success_retention_days=success_retention_days,
            failed_retention_hours=failed_retention_hours,
            apply=not dry_run,
        )
        return report.to_dict()

    # --- system ------------------------------------------------------------------

    @app.get("/api/system/status")
    async def system_status() -> dict[str, Any]:
        st = await asyncio.to_thread(backend.status)
        return {
            "backend": st.info.get("backend", "docker"),
            "docker_available": st.available,
            "image_name": st.image,
            "image_exists": st.image_present,
            "detail": st.detail,
            # image_exists is None when the backend cannot check it (Kubernetes).
            "ready": st.available and st.image_present is not False,
            "active_jobs": len(store.active_ids()),
            "server_cpus": os.cpu_count(),
        }

    return app


def build_backend(
    settings: Settings,
    env: Mapping[str, str] | None = None,
    sa_dir: Path = SERVICE_ACCOUNT_DIR,
) -> ExecutionBackend:
    """The execution backend ``settings.backend`` names (EEMT_BACKEND)."""
    if settings.backend == "kubernetes":
        return kubernetes_backend(
            settings.workflow_image,
            settings.data_dir,
            settings.db_path,
            memory=settings.job_memory,
            container_user=settings.container_user,
            env=env,
            sa_dir=sa_dir,
        )
    return docker_backend(
        settings.workflow_image,
        settings.db_path,
        user=settings.container_user,
        memory=settings.job_memory,
    )


def app_from_env() -> FastAPI:
    """Factory for ``uvicorn --factory app:app_from_env``."""
    settings = Settings.from_env()
    return create_app(settings, build_backend(settings))


def main() -> None:
    logging.basicConfig(
        level=logging.INFO, format="%(asctime)s %(levelname)s %(name)s: %(message)s"
    )
    settings = Settings.from_env()
    uvicorn.run(app_from_env(), host=settings.host, port=settings.port)


if __name__ == "__main__":
    main()
