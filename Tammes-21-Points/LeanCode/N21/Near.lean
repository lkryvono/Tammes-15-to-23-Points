import N21.Ends
import N21.KB0

/-! # 21 points: the neighbourhood of the reference (worker E)

The tree of boxes `into0` (written by work/E/blk/gen.py from X4's tree) ends in boxes, these are the boxes of worker D (N21/Ends.lean). -/

namespace N21
open Tammes Tammes.CertK

theorem faces0 : triples 21 K0.F = faces := by decide +kernel
theorem near : ∀ c : ℝ, c ≤ 699498431066477 / 10 ^ 15 → SNear c0 c edges faces prod (1913 / 1000000) :=
  near_of K0.root (faces0 ▸ into0) (by decide +kernel)

end N21
#print axioms N21.near
