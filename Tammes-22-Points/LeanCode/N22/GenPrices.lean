import Tammes.WideWRoot
import Tammes.WideFoundW
import Tammes.WideFaceStar
import N22.GenJ

/-! # The prices of the search with 22 vertices (written by work/C/genw/mkw.py) -/

noncomputable section
namespace N22
open Tammes Tammes.Wide Tammes.CertK

/-- the weights of the degrees 4, 5, 6, 7 -/
def gVl : List ℤ := [-154827337, -170886556, -187769324, -205887417]
abbrev gV : ℕ → ℤ := fun d => gVl.getD (d - 4) 0
theorem hV : ∀ i < 4, gV (4 + i) = -(qf VN i : ℤ) := by decide +kernel
theorem sy : symQ Q = true := by decide +kernel
/-- every map has 120 different darts with labels in `1 .. 22` -/
theorem good : goodHulls 22 HH nH 0 = true := by decide +kernel

end N22
end
