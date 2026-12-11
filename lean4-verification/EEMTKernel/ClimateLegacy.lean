-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTKernel.Climate
/-!
# Legacy climate forms (test oracles only)

Each definition transcribes one expression of the legacy code, operator for operator, at the
location named in its docstring (`eemt/eemt/reemt.sh`, `scripts/seaz_eemt_streaming.py`,
`scripts/eemt_smoke_test.py`). They exist so that the divergence theorems in
`EEMTVerify.Climate.Legacy` and the vectors in `equations/refvec/climate_legacy.json` can say
exactly how the legacy code differs from the canonical kernels in `EEMTKernel.Climate`. They are
not canonical and no pipeline should call them (owner, 2026-11-15: legacy variants exist only as
test oracles until removed).

`r.mapcalc` and NumPy `where(c, x, y)` are written `if c then x else y`; `np.clip(x, lo, hi)` is
`min(max(x, lo), hi)`.
-/
namespace EEMT.Climate.Legacy
variable {α : Type} [Elem α]

/-- reemt.sh:141-142 and the Python copies (`LAPSE_RATE = 0.00649`):
`tmin - 0.00649*(dem_10m - dem_1km)`. -/
def lapseReemt (tRef zRef z : α) : α := tRef - 0.00649 * (z - zRef)

/-- reemt.sh:149 / 160: `(tmax + tmin)/2` (operands in the code's order). -/
def tmeanReemt (tmin tmax : α) : α := (tmax + tmin) / 2.0

/-- reemt.sh:150-151 (`es_tmin_loc`, `es_tmax_loc`), smoke:583-585, seaz:355-357:
`if(T > 0, 0.6108*exp((17.27*T)/(T+237.3)), 0)` kPa. -/
def svpGuarded (T : α) : α :=
  if 0.0 < T then 0.6108 * Elem.exp (17.27 * T / (T + 237.3)) else 0.0

/-- reemt.sh:152 (`e_s`), smoke:587, seaz:359: `if(tmean > 0, (es_tmax + es_tmin)/2, 0)`. -/
def esGuarded (tmin tmax : α) : α :=
  if 0.0 < tmeanReemt tmin tmax then (svpGuarded tmax + svpGuarded tmin) / 2.0 else 0.0

/-- reemt.sh:173-174 (`f_tmin_topo`, `f_tmax_topo`): the guarded kernel in hPa,
`if(T > 0, 6.108*exp((17.27*T)/(T+237.3)), 0)`. -/
def svpGuardedHPa (T : α) : α :=
  if 0.0 < T then 6.108 * Elem.exp (17.27 * T / (T + 237.3)) else 0.0

/-- reemt.sh:175 (`vp_s_topo`): `if(tmean_topo > 0, (f_tmax_topo + f_tmin_topo)/2, 0)` hPa. -/
def vpSTopo (tmin tmax : α) : α :=
  if 0.0 < tmeanReemt tmin tmax then (svpGuardedHPa tmax + svpGuardedHPa tmin) / 2.0 else 0.0

/-- The supplement as printed (Rasmussen et al. 2015, VZJ doi:10.2136/vzj2014.07.0102,
Supplemental Material, p.2): `0.6108 exp(12.27 T / (T + 237.3))` kPa. SDR-047 A (approved) treats
12.27 as a typo for FAO-56's 17.27; this form is kept only to state the divergence. -/
def svpPrinted12 (T : α) : α := 0.6108 * Elem.exp (12.27 * T / (T + 237.3))

/-- `climate.svp_tetens_base10` (NWS sheet form): `6.11 * 10^(7.5 T / (237.3 + T))` hPa. -/
def svpBase10 (T : α) : α := 6.11 * Elem.rpow 10.0 (7.5 * T / (237.3 + T))

/-- seaz:371 and smoke:602 (`vp_loc`): `6.11 * (10.0 ** (7.5*T / (237.3 + T + eps)))`,
`eps = 1e-10` hPa. -/
def vpLocPython (T : α) : α := 6.11 * Elem.rpow 10.0 (7.5 * T / (237.3 + T + 0.0000000001))

/-- reemt.sh:171 (`vp_loc`): `6.11*(10^(7.5*tmin_topo)/(237.3+tmin_topo))` - the exponent's
parenthesis closes before the division. -/
def vpLocReemt (T : α) : α := 6.11 * (Elem.rpow 10.0 (7.5 * T) / (237.3 + T))

/-- reemt.sh:165 (`g_psy`) as a function of the pressure: `1013*P` with `P` in kPa. -/
def gPsy (P : α) : α := 1013.0 * P

/-- reemt.sh:165 pressure inside `g_psy`: `101.3*((293-0.00649*dem_10m)/293)^5.26` kPa. -/
def pressureReemt (z : α) : α := 101.3 * Elem.rpow ((293.0 - 0.00649 * z) / 293.0) 5.26

/-- reemt.sh:177 numerator of `p_a`: `101325*exp(-9.80665*0.289644*dem_10m/(8.31447*288.15))` Pa
(the molar mass written as 0.289644). -/
def pressureIsoReemt (z : α) : α :=
  101325.0 * Elem.exp (-9.80665 * 0.289644 * z / (8.31447 * 288.15))

/-- reemt.sh:177 divisor of `p_a`: `p / (287.35*tmean_topo*273.125)`, `p` in Pa. -/
def rhoA (p T : α) : α := p / (287.35 * T * 273.125)

/-- reemt.sh:177 as written: `p_a` from elevation and mean temperature. -/
def rhoAReemt (z T : α) : α := rhoA (pressureIsoReemt z) T

/-- reemt.sh:157, 159: `S_i = total_sun/flat_total_sun`, `tmax_topo = tmax_loc+(S_i-(1/S_i))`. -/
def tmaxTopoReemt (tmaxLoc S : α) : α := tmaxLoc + (S - 1.0 / S)

/-- seaz:367: `tmean_topo = (tmax_loc + tmin_loc)/2 + (S_i - 1/S_i)/2`. -/
def tmeanTopoSeaz (tminLoc tmaxLoc S : α) : α :=
  (tmaxLoc + tminLoc) / 2.0 + (S - 1.0 / S) / 2.0

/-- `np.clip(x, 0.01, 100.0)`. -/
def clip (x : α) : α := if x < 0.01 then 0.01 else if 100.0 < x then 100.0 else x

/-- `climate.solar_index_domain_mean_proxy`, smoke:592-593 and seaz:364-365:
`clip(where(flat_sun_mean > eps, total_sun / flat_sun_mean, 1.0), 0.01, 100.0)`, `eps = 1e-10`;
`m` is the domain mean of the terrain total (not a flat-surface run). -/
def solarIndexProxy (t m : α) : α := clip (if 0.0000000001 < m then t / m else 1.0)

/-- reemt.sh:167 (`m_vp`): `0.04145*exp(0.06088*tmean_topo)` - identical to the canonical
`svpSlopeFit` (SDR-045 S). -/
def mVp (T : α) : α := 0.04145 * Elem.exp (0.06088 * T)

end EEMT.Climate.Legacy
