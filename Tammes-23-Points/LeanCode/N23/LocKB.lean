import Tammes.LocSevenK
import N23.LocKB0
import N23.LocKB1

/-! # The kernel checks of a local certificate for 23 points (22 points of the core) -/

namespace N23.LocDataB
open Tammes.Loc.K
theorem loc1 : LocDataB.inst.ok1 = true := Inst.ok1_of_rest (Inst.rest_step loc1_0 (Inst.rest_step loc1_1 (by decide +kernel)))
theorem loc2 : LocDataB.inst.ok27 [] = true := by decide +kernel
theorem loc3 : LocDataB.inst.ok37 [] = true := by decide +kernel
end N23.LocDataB
