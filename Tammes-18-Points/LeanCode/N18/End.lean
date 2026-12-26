import N18.Angles
import N18.Loc

/-! # 18 points: the end of the proof

`tammes18_of`: the theorem from the three statements that are still open: `search` (part C), `out` and `near` (part F). Local uniqueness (part D) is filled in; `del` may be
any number up to `363/64000`. -/

namespace N18
open Tammes

theorem tammes18_of {left : List (List (Triple 18))} {del : ℝ} (dl : del ≤ 363 / 64000)
    (search : SSearchD c0 4 7 (faces :: left)) (out : ∀ l ∈ left, SOut c0 l)
    (near : ∀ c : ℝ, c ≤ 648695832223217 / 10 ^ 15 → SNear c0 c edges faces prod del) : Tammes18 :=
  (⟨search, out, near, fun c X h => (local_unique c X h).mono dl⟩ : Rest18 left del).tammes18

end N18
#print axioms N18.tammes18_of
