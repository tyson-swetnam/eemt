# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""GRASS r.sun on synthetic fixtures against values computed from the Lean kernels.

``tests/fixtures/grass/grass_outputs.json`` holds what GRASS (the workflow image; its id
and ``g.version -rge`` are recorded in the file) returned on the fixtures of
``tests/fixtures/grass/make_fixtures.py``; ``run_grass_fixtures.sh`` regenerates it. The
kernel side is the ``grass_*`` cases of the reference vectors, built in
``lean4-verification/EEMTKernel/Cases/GrassFixture.lean`` (and
``Cases/TerrainHorizon.lean``) at the fixture geometry. The comparisons read committed
files and need neither GRASS nor NumPy; ``test_capture_reproduces`` (marker ``grass``)
re-runs GRASS when it is installed.

Tolerances are fixed before looking at the GRASS numbers, from stated causes; a value
outside them is a finding to investigate, never a reason to widen them.
"""

from __future__ import annotations

import json
import math
import os
import shutil
import subprocess
import sys
from pathlib import Path
from typing import Any

import pytest
import refvec_data as rv

FIX = rv.REPO / "tests" / "fixtures" / "grass"
OUT = FIX / "grass_outputs.json"

# Incidence angle (degrees), a priori:
# * the plane rasters are float32: |z| <= 2077 m rounds by <= 2^-24 * 2048 = 1.2e-4 m;
#   Horn's gradient on 10 m cells (weights 4 per side, divided by 8 * 10 m) errs by
#   <= 1.2e-5, i.e. the 30-degree slope by <= 1.2e-5 * cos^2(30 deg) rad = 5.2e-4 deg
#   and the aspect by <= 1.2e-5 / tan(30 deg) rad = 1.2e-3 deg; the normal's direction
#   errs by
#   <= sqrt(5.2e-4^2 + (sin 30 deg * 1.2e-3)^2) = 7.9e-4 deg, which bounds the change of
#   the incidence angle (an angle to that normal);
# * r.slope.aspect and r.sun store slope, aspect and incidout as float32 degrees:
#   <= 2^-24 * 360 = 2.1e-5 deg each, three times;
# * the latitude: the fixture's centre latitude (GDAL/PROJ) and r.sun's own projection
#   of the cell centre agree to far below 1e-9 deg.
# Sum <= 8.6e-4 deg; the tolerance is 2e-3 deg.
INCIDENCE_TOL_DEG = 2e-3
# The kernel's s0 at which r.sun may still write NULL (sun at the plane): sin(2e-3 deg).
NULL_S0 = math.sin(math.radians(INCIDENCE_TOL_DEG))
# Shadow decisions: the wall cell nearest the probe spans 65 m to 75 m, so r.sun's
# horizon lies between the kernel's H at 75 m and at 65 m (vector cases
# grass_wall_band_far / _near; both include the curvature drop). A noon altitude inside
# that band is not decided; outside it, with 0.05 deg for r.sun's float32 elevations and
# step positions, it is.
SHADOW_MARGIN_RAD = math.radians(0.05)


@pytest.fixture(scope="module")
def grass() -> dict[str, Any]:
    return json.loads(OUT.read_text())


@pytest.fixture(scope="module")
def kernel() -> dict[tuple[str, str], dict[str, float]]:
    """(row id, case name) -> outputs, for every ``grass_*`` vector case."""
    out = {}
    for name in ("radiation.json", "solar.json", "terrain-horizon.json"):
        for e in rv.load_file(name)["equations"]:
            for c in e["cases"]:
                if c["name"].startswith("grass_"):
                    out[(e["id"], c["name"])] = rv.case_outputs(c) | {
                        "_in": rv.case_inputs(c)
                    }
    return out


def test_provenance_recorded(grass: dict[str, Any]) -> None:
    """The capture names the image (by id) and the GRASS build (g.version -rge)."""
    assert grass["image_id"].startswith("sha256:"), grass["image_id"]
    rge = "\n".join(grass["g_version_rge"])
    assert "version=" in rge and "build_date=" in rge, rge
    assert grass["params"]["nprocs"] == 1


def test_fixture_latitude_is_the_kernel_latitude(
    grass: dict[str, Any], kernel: dict[tuple[str, str], dict[str, float]]
) -> None:
    """The Lean cases use the latitude the fixture generator recorded
    (GrassFixture.latDeg)."""
    lat = math.radians(grass["fixtures"]["centre_lat_deg"])
    got = kernel[("solar.altitude", "grass_noon_d172")]["_in"]["lat_rad"]
    assert abs(got - lat) <= 1e-15, (got, lat)


def test_plane_incidence(
    grass: dict[str, Any], kernel: dict[tuple[str, str], dict[str, float]]
) -> None:
    """r.sun mode 1 ``incidout`` at the plane centres equals the kernel
    ``incidenceAngleDeg (cosIncidence φ δ T γ A_N)`` within ``INCIDENCE_TOL_DEG``; where
    r.sun
    writes NULL (sun behind the plane) the kernel's ``s0`` is at most ``NULL_S0``."""
    checked = nulls = 0
    bad = []
    for plane, d in grass["planes"].items():
        side = plane.split("_")[1]
        for key, v in d["mode1"].items():
            case = f"grass_plane_{side}_{key}"
            s0 = kernel[("radiation.cos_incidence", case)]["s0"]
            got = v["incid_deg"]
            if got is None:
                nulls += 1
                if s0 > NULL_S0:
                    bad.append(f"{case}: r.sun NULL, kernel s0 = {s0}")
                continue
            want = kernel.get(("radiation.incidence_angle_output", case))
            if want is None:
                bad.append(f"{case}: r.sun {got} deg, kernel s0 = {s0} (sun behind)")
                continue
            checked += 1
            if abs(got - want["theta_deg"]) > INCIDENCE_TOL_DEG:
                bad.append(f"{case}: r.sun {got} deg, kernel {want['theta_deg']} deg")
    assert checked >= 30 and not bad, "\n".join(bad)
    assert nulls > 0  # the fixture set exercises the NULL branch too


def test_wall_noon_shadows(
    grass: dict[str, Any], kernel: dict[tuple[str, str], dict[str, float]]
) -> None:
    """At noon the sun is due south of every probe (|δ| < φ). The south wall shades the
    probe 65-75 m north of it exactly when the kernel's noon altitude is below the
    kernel's horizon band; every other probe's nearest obstacle towards the south is the
    same wall seen from >= 965 m (case grass_wall_from_centre) or nothing, so it is lit
    whenever the noon altitude exceeds that horizon. r.sun's beam is 0 in shadow and
    positive when lit."""
    h_far = kernel[("horizon.height", "grass_wall_band_far")]["H_rad"]
    h_near = kernel[("horizon.height", "grass_wall_band_near")]["H_rad"]
    h_centre = kernel[("horizon.height", "grass_wall_from_centre")]["H_rad"]
    decided = 0
    bad = []
    for wall, d in grass["walls"].items():
        for day, probes in d["noon_beam_Wm2"].items():
            alt = kernel[("solar.altitude", f"grass_noon_{day}")]["altitude_rad"]
            for probe, beam in probes.items():
                if wall == "wall_S" and probe == "near_S":
                    if alt < h_far - SHADOW_MARGIN_RAD:
                        want_shadow = True
                    elif alt > h_near + SHADOW_MARGIN_RAD:
                        want_shadow = False
                    else:
                        continue  # inside the band: not decided a priori
                else:
                    assert alt > h_centre + SHADOW_MARGIN_RAD, (day, alt, h_centre)
                    want_shadow = False
                decided += 1
                is_shadow = beam is not None and beam == 0.0
                if is_shadow != want_shadow or beam is None:
                    bad.append(
                        f"{wall} {day} {probe}: r.sun beam {beam}, kernel says "
                        f"{'shadow' if want_shadow else 'lit'} (h = "
                        f"{math.degrees(alt):.3f} deg)"
                    )
    shaded = [
        day
        for day, p in grass["walls"]["wall_S"]["noon_beam_Wm2"].items()
        if p["near_S"] == 0.0
    ]
    assert decided == 60 and not bad, "\n".join(bad)
    assert shaded, "the fixture set must exercise a shaded noon probe"


@pytest.mark.grass
def test_capture_reproduces(grass: dict[str, Any], tmp_path: Path) -> None:
    """Inside the workflow image: rebuild the fixtures, run GRASS again and require the
    committed values (same image, same inputs, nprocs = 1)."""
    if shutil.which("grass") is None:
        pytest.skip("GRASS is not installed here (run inside the workflow image)")
    fx = tmp_path / "fx"
    subprocess.run(
        [sys.executable, str(FIX / "make_fixtures.py"), str(fx)],
        check=True,
        capture_output=True,
    )
    meta = json.loads((fx / "fixtures.json").read_text())
    assert meta["float32_sha256"] == grass["fixtures"]["float32_sha256"]
    out = tmp_path / "out.json"
    env = os.environ | {
        "EEMT_GRASS_IMAGE_ID": grass["image_id"],
        "EEMT_GRASS_IMAGE_TAG": grass["image_tag"],
    }
    subprocess.run(
        [
            "grass",
            "--tmp-project",
            "EPSG:32612",
            "--exec",
            sys.executable,
            str(FIX / "grass_capture.py"),
            str(fx),
            str(out),
        ],
        check=True,
        capture_output=True,
        env=env,
    )
    again = json.loads(out.read_text())
    if again["g_version_rge"] != grass["g_version_rge"]:
        pytest.skip("a different GRASS build; regenerate with run_grass_fixtures.sh")
    assert again["planes"] == grass["planes"]
    assert again["walls"] == grass["walls"]
