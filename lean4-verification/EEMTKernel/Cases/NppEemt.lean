-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTKernel.FloatInst
import EEMTKernel.NppEemt
import EEMTKernel.RefVec
/-! Reference-vector cases for the `npp_eemt` family. -/
namespace EEMT.RefVec

/-- `npp_eemt.lieth_temp`. Registry domain: T in [-60, 60] °C. -/
def liethTempSpec : Spec where
  id := "npp_eemt.lieth_temp"
  leanDecl := "EEMT.nppTemp"
  inputs := #["T_degC"]
  outputs := #["npp_g_m2_yr"]
  exact := false
  eval := fun xs => #[nppTemp (xs[0]!)]
  cases := #[
    { name := "lower_bound_m60C", cls := "boundary", inputs := #[-60.0] },
    { name := "cold_m40C", cls := "interior", inputs := #[-40.0] },
    { name := "frozen_m10C", cls := "interior", inputs := #[-10.0] },
    { name := "zero_C", cls := "interior", inputs := #[0.0] },
    { name := "sdr001_5C", cls := "regression", inputs := #[5.0] },
    { name := "near_midpoint_11_05C", cls := "interior", inputs := #[11.05] },
    { name := "typical_15C", cls := "interior", inputs := #[15.0] },
    { name := "warm_25C", cls := "interior", inputs := #[25.0] },
    { name := "hot_40C", cls := "interior", inputs := #[40.0] },
    { name := "upper_bound_60C", cls := "boundary", inputs := #[60.0] }
  ]

def nppEemtFamily : Family := { name := "npp_eemt", specs := #[liethTempSpec] }

end EEMT.RefVec
