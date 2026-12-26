import Tammes.WideWRoot
import Tammes.WideFoundW
import Tammes.WideFaceStar
import N19.GenJ

/-! # The prices of the search with 19 vertices (written by work/C/genw/mkw.py) -/

noncomputable section
namespace N19
open Tammes Tammes.Wide Tammes.CertK

/-- the weights of the degrees 4, 5, 6, 7 -/
def gVl : List ℤ := [-84002066, -95531762, -106649682, -119414702]
abbrev gV : ℕ → ℤ := fun d => gVl.getD (d - 4) 0
theorem hV : ∀ i < 4, gV (4 + i) = -(qf VN i : ℤ) := by decide +kernel
theorem sy : symQ Q = true := by decide +kernel
/-- every map has 102 different darts with labels in `1 .. 19` -/
theorem good : goodHulls 19 HH nH 0 = true := by decide +kernel

end N19
end
