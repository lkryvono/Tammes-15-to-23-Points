import N20.Loc
import N20.GenSearch

/-! # 20 points: the last step (worker E)

The search (part C) and local uniqueness of the core (part D) are filled in. Open are only `out`, the certificates of the triangulations of the list `left`, and `near`,
the neighbourhood of the reference (part F). -/

namespace N20
open Tammes

theorem tammes20_rest (out : ∀ l ∈ left, SOut c0 l) (near : ∀ c : ℝ, c ≤ 676477138129742 / 10 ^ 15 → SNear c0 c edges faces prod (111 / 10000)) : Tammes20 :=
  (⟨search, out, near, local_unique⟩ : Rest20 left (111 / 10000)).tammes20

end N20
