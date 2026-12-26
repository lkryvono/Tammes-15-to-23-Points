import N21.RefA
import N21.RefB
import N21.RefC

/-! # Reference for 21 points: the whole check -/

namespace N21
open Tammes.RefK

theorem refData_ok : refData.check = true := by rw [Data.check, ref1, ref2, ref3, ref4, ref5, ref6, ref7]; rfl

end N21
