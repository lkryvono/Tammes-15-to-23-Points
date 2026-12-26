import N15.LocData1
import N15.LocData2

/-! # The kernel checks of the two local certificates for 15 points -/

namespace N15
open Tammes.Loc.K
theorem loc11 : LocData1.inst.ok1 = true := by decide +kernel
theorem loc12 : LocData1.inst.ok2 = true := by decide +kernel
theorem loc13 : LocData1.inst.ok3 = true := by decide +kernel
theorem loc21 : LocData2.inst.ok1 = true := by decide +kernel
theorem loc22 : LocData2.inst.ok2 = true := by decide +kernel
theorem loc23 : LocData2.inst.ok3 = true := by decide +kernel
end N15
