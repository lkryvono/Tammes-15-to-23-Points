import N22.RefA
import N22.RefB
import N22.RefC

/-! # Reference for 22 points: the whole check -/

namespace N22
open Tammes.RefK

theorem refData_ok : refData.check = true := by rw [Data.check, ref1, ref2, ref3, ref4, ref5, ref6, ref7]; rfl

end N22
