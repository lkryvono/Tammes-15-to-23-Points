import N16.Angles
import N16.Loc

/-! # 16 points: the end of the proof

`tammes16_of`: the theorem from the three statements that are still open: `search` (part C), `out` and `near` (part F). Local uniqueness (part D) is filled in; `del` may be
any number up to `3/50`. -/

namespace N16
open Tammes

theorem tammes16_of {left : List (List (Triple 16))} {del : ℝ} (dl : del ≤ 3 / 50)
    (search : SSearchD c0 4 7 (faces :: left)) (out : ∀ l ∈ left, SOut c0 l)
    (near : ∀ c : ℝ, c ≤ 612294616482727 / 10 ^ 15 → SNear c0 c edges faces prod del) : Tammes16 :=
  (⟨search, out, near, fun c X h => (local_unique c X h).mono dl⟩ : Rest16 left del).tammes16

end N16
#print axioms N16.tammes16_of
