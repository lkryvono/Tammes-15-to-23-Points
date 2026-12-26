import N15.End
import N15.GenSearch

/-! # 15 points: the last step (worker E)

The search (part C) is filled in. Open are `Tammes16`, `out`, the certificates of the triangulations of the list `left`, and `near`, the neighbourhoods of the two
optimal configurations with the same triangulation (part F). -/

namespace N15
open Tammes

theorem tammes15_rest (h16 : N16.Tammes16) (out : ∀ l ∈ left, SOut c0 l)
    (near : ∀ c : ℝ, c ≤ 592605902925104 / 10 ^ 15 → SNears c0 c edges faces [prod1, prod2] (89 / 6400)) : Tammes15 :=
  tammes15_of le_rfl h16 search out near

end N15
