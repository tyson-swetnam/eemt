-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTKernel.FloatInst
import EEMTKernel.Solar.Geometry
import EEMTKernel.Radiation
import EEMTKernel.RefVec
/-!
# Geometry of the GRASS fixtures (`tests/fixtures/grass/`)

The synthetic rasters of `tests/fixtures/grass/make_fixtures.py`: 30° planes facing N, E, S, W
and flat plains with a 150 m wall, 200 × 200 cells of 10 m in EPSG:32612, centred on the UTM 12N
central meridian. `tests/refvec/test_grass_rsun.py` compares what GRASS r.sun returns on them
with the vector cases built here (class `regression`, names `grass_*`), so the GRASS check runs
against values computed from the Lean kernels, not against a Python copy.

* `latDeg`: the latitude of the centre cell, as `fixtures.json` (`centre_lat_deg`) records it.
* Plane cases: day 80, 172, 355 at 09:00, 12:00, 15:00 local solar time; `T = (t − 12) π/12`;
  declination `declination (dayAngle d)` (the r.sun `com_declin` value with astronomical sign);
  slope π/6; compass aspect of the downslope direction (N 0, E π/2, S π, W 3π/2).
* Wall cases: noon solar altitude on the three days; the horizon of the probe 9 cells in from a
  wall side, whose nearest wall cell spans 65 m to 75 m (`horizon.height` cases in
  `Cases/TerrainHorizon.lean`).
-/
namespace EEMT.RefVec.GrassFixture

/-- Centre latitude of the fixtures in degrees (`fixtures.json`, GDAL/PROJ transform of the
centre cell, E = 500000 m, N = 3597005 m in EPSG:32612). -/
def latDeg : Float := 32.510246936326084

def piF : Float := 3.141592653589793

/-- A `regression` case. -/
def reg (n : String) (xs : Array Float) : Case := { name := n, cls := "regression", inputs := xs }

def lat : Float := latDeg * piF / 180.0

def days : List Float := [80.0, 172.0, 355.0]

def times : List Float := [9.0, 12.0, 15.0]

def decl (d : Float) : Float := EEMT.Solar.declination (EEMT.Solar.dayAngle d)

def hourAngle (t : Float) : Float := (t - 12.0) * piF / 12.0

def slope : Float := 0.5235987755982988

/-- (name, compass aspect of the downslope direction in radians). -/
def aspects : List (String × Float) :=
  [("N", 0.0), ("E", piF / 2.0), ("S", piF), ("W", 1.5 * piF)]

/-- Four digits of the solar time, as the capture names it (`9.0 ↦ "0900"`). -/
def hhmm (t : Float) : String :=
  let n := (t * 100.0).toUInt64.toNat
  (if n < 1000 then "0" else "") ++ toString n

def dayName (d : Float) : String := toString d.toUInt64.toNat

/-- `(case name, [lat, decl, T, γ, A_N])` for every plane, day and time. -/
def planeInputs : List (String × Array Float) := Id.run do
  let mut out := []
  for (side, an) in aspects do
    for d in days do
      for t in times do
        out := out ++ [(s!"grass_plane_{side}_d{dayName d}_t{hhmm t}",
          #[lat, decl d, hourAngle t, slope, an])]
  return out

/-- `radiation.cos_incidence` cases at the plane fixtures. -/
def cosIncidenceCases : Array Case :=
  (planeInputs.map fun (n, xs) => reg n xs).toArray

/-- `radiation.incidence_angle_output` cases: `s0 = cosIncidence(…)` at the plane fixtures where
the sun is in front of the plane (`s0 > 1e-6`, the row's domain); r.sun writes NULL otherwise. -/
def incidenceAngleCases : Array Case :=
  (planeInputs.filterMap fun (n, xs) =>
    let s := EEMT.Radiation.cosIncidence xs[0]! xs[1]! xs[2]! xs[3]! xs[4]!
    if 0.000001 ≤ s && s ≤ 1.0 then some (reg n #[s]) else none).toArray

/-- `solar.altitude` cases: noon at the fixture latitude on the three days. -/
def noonAltitudeCases : Array Case :=
  (days.map fun d => reg s!"grass_noon_d{dayName d}" #[lat, decl d, 0.0]).toArray

end EEMT.RefVec.GrassFixture
