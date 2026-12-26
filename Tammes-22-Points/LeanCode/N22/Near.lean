import N22.Ends
import N22.KB0

/-! # 22 points: the neighbourhood of the reference (worker E)

The tree of boxes `into0` (written by work/E/blk/gen.py from X4's tree) ends in boxes, these are the boxes of worker D (N22/Ends.lean). -/

namespace N22
open Tammes Tammes.CertK

theorem faces0 : triples 22 K0.F = faces := by decide +kernel
theorem near : ∀ c : ℝ, c ≤ 710306258579791 / 10 ^ 15 → SNear c0 c edges faces prod (2617 / 250000) :=
  near_of K0.root (faces0 ▸ into0) (by decide +kernel)

end N22
#print axioms N22.near
