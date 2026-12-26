import N18.End
import N18.GenSearch

/-! # 18 points: the last step (worker E)

The search (part C) is filled in. Open are only `out`, the certificates of the triangulations of the list `left`, and `near`, the neighbourhood of the reference (part F). -/

namespace N18
open Tammes

theorem tammes18_rest (out : ∀ l ∈ left, SOut c0 l) (near : ∀ c : ℝ, c ≤ 648695832223217 / 10 ^ 15 → SNear c0 c edges faces prod (363 / 64000)) : Tammes18 :=
  tammes18_of le_rfl search out near

end N18
