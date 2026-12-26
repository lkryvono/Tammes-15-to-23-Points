import N16.End
import N16.GenSearch

/-! # 16 points: the last step (worker E)

The search (part C) is filled in. Open are only `out`, the certificates of the triangulations of the list `left`, and `near`, the neighbourhood of the reference (part F). -/

namespace N16
open Tammes

theorem tammes16_rest (out : ∀ l ∈ left, SOut c0 l) (near : ∀ c : ℝ, c ≤ 612294616482727 / 10 ^ 15 → SNear c0 c edges faces prod (3 / 50)) : Tammes16 :=
  tammes16_of le_rfl search out near

end N16
