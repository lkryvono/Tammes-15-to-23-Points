import Tammes.WideWRoot
import Tammes.WideFoundW
import Tammes.WideFaceStar
import N23.GenJ

/-! # The prices of the search with 23 vertices (written by work/C/genw/mkw.py) -/

noncomputable section
namespace N23
open Tammes Tammes.Wide Tammes.CertK

/-- the weights of the degrees 4, 5, 6, 7 -/
def gVl : List ℤ := [-156886212, -172121880, -188181099, -205887417]
abbrev gV : ℕ → ℤ := fun d => gVl.getD (d - 4) 0
theorem hV : ∀ i < 4, gV (4 + i) = -(qf VN i : ℤ) := by decide +kernel
theorem sy : symQ Q = true := by decide +kernel
/-- every map has 126 different darts with labels in `1 .. 23` -/
theorem good : goodHulls 23 HH nH 0 = true := by decide +kernel

end N23
end
