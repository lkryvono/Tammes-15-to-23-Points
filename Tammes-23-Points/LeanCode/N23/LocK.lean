import Tammes.LocSevenK
import N23.LocK0
import N23.LocK1

/-! # The kernel checks of a local certificate for 23 points (22 points of the core) -/

namespace N23.LocData
open Tammes.Loc.K
theorem loc1 : LocData.inst.ok1 = true := Inst.ok1_of_rest (Inst.rest_step loc1_0 (Inst.rest_step loc1_1 (by decide +kernel)))
theorem loc2 : LocData.inst.ok27 [] = true := by decide +kernel
theorem loc3 : LocData.inst.ok37 [] = true := by decide +kernel
end N23.LocData
