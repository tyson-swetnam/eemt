# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""GET /api/jobs/{id}/logs reads only the end of the log (F-C-558).

The endpoint is unauthenticated and polled every few seconds by the page, so its
cost must not grow with the size of the log: the tail is read backwards in blocks,
``tail`` is capped, and ``tail <= 0`` means the default, not the whole file.
"""

from __future__ import annotations

import tracemalloc
from pathlib import Path

import pytest
from fakes import FakeBackend
from web_helpers import AUTH, TOKEN, upload, wait_for
from web_helpers import submit as submit_job

pytestmark = pytest.mark.web

MIB = 1 << 20


def big_log(path: Path, n_lines: int, width: int = 100) -> list[str]:
    lines = [f"{i:08d} " + "x" * (width - 10) + "\n" for i in range(n_lines)]
    path.write_text("".join(lines))
    return lines


@pytest.mark.parametrize("tail", [1, 5, 200])
def test_tail_matches_the_last_lines(tmp_path: Path, tail: int) -> None:
    from app import _tail

    log = tmp_path / "eemt-job.log"
    lines = big_log(log, 5000)
    assert _tail(log, tail) == "".join(lines[-tail:])


def test_tail_of_small_and_odd_files(tmp_path: Path) -> None:
    from app import _tail

    log = tmp_path / "log"
    log.write_bytes(b"")
    assert _tail(log, 10) == ""
    log.write_bytes(b"one\ntwo\nthree")  # no final newline
    assert _tail(log, 2) == "two\nthree"
    assert _tail(log, 10) == "one\ntwo\nthree"
    log.write_bytes(b"a\r\nb\r\nc\r\n")
    assert _tail(log, 2) == "b\r\nc\r\n"
    # A multi-byte character across a block boundary is decoded whole.
    text = ("é" * 50_000 + "\n") * 3
    log.write_text(text, encoding="utf-8")
    assert _tail(log, 1) == "é" * 50_000 + "\n"
    assert _tail(tmp_path / "missing", 5) == ""


def test_tail_reads_only_the_end_of_a_large_log(tmp_path: Path) -> None:
    """A 40 MiB log: the tail of 200 lines must not load the file."""
    from app import _tail

    log = tmp_path / "eemt-job.log"
    big_log(log, 40 * MIB // 100 + 1)
    assert log.stat().st_size >= 40 * MIB
    tracemalloc.start()
    try:
        text = _tail(log, 200)
        _, peak = tracemalloc.get_traced_memory()
    finally:
        tracemalloc.stop()
    assert len(text.splitlines()) == 200
    assert peak < 2 * MIB, f"peak traced allocation {peak / MIB:.1f} MiB"


def test_tail_is_capped_and_never_the_whole_file(tmp_path: Path) -> None:
    from app import LOG_TAIL_DEFAULT, LOG_TAIL_MAX, LOG_TAIL_MAX_BYTES, _tail

    log = tmp_path / "eemt-job.log"
    lines = big_log(log, LOG_TAIL_MAX + 1000)
    for tail in (0, -1):
        assert _tail(log, tail) == "".join(lines[-LOG_TAIL_DEFAULT:])
    assert _tail(log, 10**9) == "".join(lines[-LOG_TAIL_MAX:])
    # One endless line: at most LOG_TAIL_MAX_BYTES of it.
    log.write_bytes(b"y" * (3 * LOG_TAIL_MAX_BYTES))
    assert len(_tail(log, 1)) == LOG_TAIL_MAX_BYTES


def test_byte_cap_never_returns_a_partial_first_line(tmp_path: Path) -> None:
    """When LOG_TAIL_MAX_BYTES stops the backward read before enough lines
    are found, the cut first line (which may start inside a multi-byte
    character) is dropped: only whole lines are returned."""
    from app import LOG_TAIL_MAX, LOG_TAIL_MAX_BYTES, _tail

    log = tmp_path / "eemt-job.log"
    # 4000 lines of 401 bytes (1.5 MiB) with a 2-byte character in each.
    lines = [f"{i:08d} " + "é" * 196 + "\n" for i in range(4000)]
    log.write_text("".join(lines), encoding="utf-8")
    assert log.stat().st_size > LOG_TAIL_MAX_BYTES
    got = _tail(log, LOG_TAIL_MAX)
    assert "\ufffd" not in got
    kept = got.splitlines(True)
    assert kept == lines[-len(kept) :]
    assert len(got.encode()) <= LOG_TAIL_MAX_BYTES
    assert len(kept) == LOG_TAIL_MAX_BYTES // len(lines[0].encode())


def test_logs_endpoint_tail_zero_is_the_default(tmp_path: Path) -> None:
    from app import LOG_TAIL_DEFAULT, create_app
    from fastapi.testclient import TestClient
    from settings import Settings

    lines = [f"line {i}" for i in range(LOG_TAIL_DEFAULT + 30)]
    settings = Settings.for_data_dir(tmp_path / "data", api_token=TOKEN)
    with TestClient(create_app(settings, FakeBackend(lines)), headers=AUTH) as c:
        job_id = submit_job(c, upload(c))
        wait_for(lambda: c.get(f"/api/jobs/{job_id}").json()["status"] == "completed")
        r = c.get(f"/api/jobs/{job_id}/logs", params={"tail": 0})
    assert r.status_code == 200
    assert r.text.splitlines() == lines[-LOG_TAIL_DEFAULT:]
