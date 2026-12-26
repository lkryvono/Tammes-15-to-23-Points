import N22.LocK0
import N22.LocK1
import N22.LocK2

/-! # The three kernel checks of the local certificate for 22 points -/

namespace N22
open Tammes.Loc.K
theorem loc1 : LocData.inst.ok1 = true := Inst.ok1_of_rest (Inst.rest_step loc1_0 (Inst.rest_step loc1_1 (Inst.rest_step loc1_2 (by decide +kernel))))
theorem loc2 : LocData.inst.ok2 = true := by decide +kernel
theorem loc3 : LocData.inst.ok3 = true := by decide +kernel
end N22
