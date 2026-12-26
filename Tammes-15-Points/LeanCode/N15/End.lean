import N15.Angles
import N15.Loc

/-! # 15 points: the end of the proof

`tammes15_of`: the theorem from the three statements that are still open: `search` (part C), `out` and `near` (part F). Local uniqueness (part D) is filled in; `del` may be
any number up to `89/6400`. The theorem for 16 points is needed for
"there are no 16 points with inner products at most `c0`". -/

namespace N15
open Tammes

theorem tammes15_of {left : List (List (Triple 15))} {del : ℝ} (dl : del ≤ 89 / 6400) (h16 : N16.Tammes16)
    (search : SSearchD c0 4 7 (faces :: left)) (out : ∀ l ∈ left, SOut c0 l)
    (near : ∀ c : ℝ, c ≤ 592605902925104 / 10 ^ 15 → SNears c0 c edges faces [prod1, prod2] del) : Tammes15 :=
  (⟨search, out, near, fun c x h => (local_unique1 c x h).mono dl, fun c x h => (local_unique2 c x h).mono dl⟩ : Rest15 left del).tammes15 h16

end N15
#print axioms N15.tammes15_of
