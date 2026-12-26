import N20.LocData

/-! # The kernel checks of the local certificate for 20 points (18 points of the core) -/

namespace N20
open Tammes.Loc.K
theorem loc1 : LocData.inst.ok1 = true := by decide +kernel
theorem loc2 : LocData.inst.ok2 = true := by decide +kernel
theorem loc3 : LocData.inst.ok3 = true := by decide +kernel
theorem loc4 : LocData.inst.holesOk LocData.holes = true := by decide +kernel
end N20
