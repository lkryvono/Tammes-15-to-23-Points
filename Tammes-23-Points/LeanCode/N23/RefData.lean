import N23.RefA
import N23.RefB
import N23.RefC

/-! # Reference for 23 points: the whole check -/

namespace N23
open Tammes.RefK

theorem refData_ok : refData.check = true := by rw [Data.check, ref1, ref2, ref3, ref4, ref5, ref6, ref7]; rfl

end N23
