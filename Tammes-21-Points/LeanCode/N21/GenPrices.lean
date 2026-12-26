import Tammes.WideWRoot
import Tammes.WideFoundW
import Tammes.WideFaceStar
import N21.GenJ

/-! # The prices of the search with 21 vertices (written by work/C/genw/mkw.py) -/

noncomputable section
namespace N21
open Tammes Tammes.Wide Tammes.CertK

/-- the weights of the degrees 4, 5, 6, 7 -/
def gVl : List ℤ := [-122708901, -136297470, -150709589, -165945258]
abbrev gV : ℕ → ℤ := fun d => gVl.getD (d - 4) 0
theorem hV : ∀ i < 4, gV (4 + i) = -(qf VN i : ℤ) := by decide +kernel
theorem sy : symQ Q = true := by decide +kernel
/-- every map has 114 different darts with labels in `1 .. 21` -/
theorem good : goodHulls 21 HH nH 0 = true := by decide +kernel

end N21
end
