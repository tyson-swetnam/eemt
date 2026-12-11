# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Run GRASS r.slope.aspect and r.sun on the synthetic fixtures and record the probe
values.

Run inside a GRASS session in the workflow image (``run_grass_fixtures.sh`` does this)::

    grass --tmp-project EPSG:32612 --exec python3 grass_capture.py <fixtures_dir>
    <out.json>

Records ``g.version -rge``, the image id passed in ``EEMT_GRASS_IMAGE_ID``, the r.sun
parameters, and per fixture:

* planes: slope and aspect (r.slope.aspect defaults, degrees) at the centre cell, and
  r.sun mode 1 ``incidout`` (degrees), ``beam_rad`` and ``glob_rad`` (W m-2) at the
  centre cell for days 80, 172, 355 at 09:00, 12:00 and 15:00 local solar time,
  shadowing on;
* walls: r.sun mode 1 ``beam_rad`` at every probe at 12:00 for days 80, 172, 355,
  shadowing on (r.sun's own line-of-sight march; no horizon maps).

``nprocs = 1`` throughout. Values are read with ``r.what`` at the probe cell centres.
"""

from __future__ import annotations

import json
import os
import sys

import grass.script as gs

DAYS = (80, 172, 355)
TIMES = (9.0, 12.0, 15.0)
LINKE, ALBEDO = 1.9, 0.2


def main(fx_dir: str, out_path: str) -> None:
    meta = json.load(open(os.path.join(fx_dir, "fixtures.json")))
    probes = meta["probes"]

    def what(maps: list[str], probe: str) -> list[float | None]:
        p = probes[probe]
        o = gs.read_command(
            "r.what",
            map=",".join(maps),
            coordinates=f"{p['x']},{p['y']}",
            null_value="NULL",
        )
        vals = o.strip().split("|")[3:]
        return [None if v in ("NULL", "*", "") else float(v) for v in vals]

    res: dict = {
        "schema": "eemt-grass-fixture/1",
        "image_id": os.environ.get("EEMT_GRASS_IMAGE_ID", "unknown"),
        "image_tag": os.environ.get("EEMT_GRASS_IMAGE_TAG", "unknown"),
        "g_version_rge": gs.read_command("g.version", flags="rge").strip().splitlines(),
        "params": {
            "linke_value": LINKE,
            "albedo_value": ALBEDO,
            "nprocs": 1,
            "days": list(DAYS),
            "times_h": list(TIMES),
        },
        "fixtures": meta,
        "planes": {},
        "walls": {},
    }
    for name in meta["planes"]:
        gs.run_command(
            "r.in.gdal",
            input=f"{fx_dir}/{name}.tif",
            output=name,
            overwrite=True,
            quiet=True,
        )
        gs.run_command("g.region", raster=name)
        gs.run_command(
            "r.slope.aspect",
            elevation=name,
            slope="slp",
            aspect="asp",
            overwrite=True,
            quiet=True,
        )
        slope, aspect = what(["slp", "asp"], "centre")
        d: dict = {"slope_deg": slope, "aspect_deg_grass": aspect, "mode1": {}}
        for day in DAYS:
            for t in TIMES:
                gs.run_command(
                    "r.sun",
                    elevation=name,
                    aspect="asp",
                    slope="slp",
                    day=day,
                    time=t,
                    linke_value=LINKE,
                    albedo_value=ALBEDO,
                    incidout="inc",
                    beam_rad="b",
                    glob_rad="g",
                    nprocs=1,
                    overwrite=True,
                    quiet=True,
                )
                inc, b, g = what(["inc", "b", "g"], "centre")
                d["mode1"][f"d{day}_t{int(t * 100):04d}"] = {
                    "incid_deg": inc,
                    "beam_Wm2": b,
                    "glob_Wm2": g,
                }
        res["planes"][name] = d
    for name in meta["walls"]:
        gs.run_command(
            "r.in.gdal",
            input=f"{fx_dir}/{name}.tif",
            output=name,
            overwrite=True,
            quiet=True,
        )
        gs.run_command("g.region", raster=name)
        gs.run_command(
            "r.slope.aspect",
            elevation=name,
            slope="slp",
            aspect="asp",
            overwrite=True,
            quiet=True,
        )
        d = {"noon_beam_Wm2": {}}
        for day in DAYS:
            gs.run_command(
                "r.sun",
                elevation=name,
                aspect="asp",
                slope="slp",
                day=day,
                time=12.0,
                linke_value=LINKE,
                albedo_value=ALBEDO,
                beam_rad="b",
                nprocs=1,
                overwrite=True,
                quiet=True,
            )
            d["noon_beam_Wm2"][f"d{day}"] = {k: what(["b"], k)[0] for k in probes}
        res["walls"][name] = d
    with open(out_path, "w") as f:
        json.dump(res, f, indent=1, sort_keys=True)
        f.write("\n")


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2])
