import N21.Final
import N21.COut
import N21.CE
import N21.GenSearch
import N21.GenSearch8

/-! # 21 points: what is open after the searches and the certificates

Only `near`, the way from the triangulation of the reference to its neighbourhood, and for 21 points the theorem on 22 points. -/

namespace N21
open Tammes

theorem tammes21_open (h22 : N22.Tammes22) (near : ∀ c : ℝ, c ≤ 699498431066477 / 10 ^ 15 → SNear c0 c edges faces prod (1913 / 1000000)) : Tammes21 :=
  tammes21_rest h22 search search8 (Ends.cons (faces_end near) (.of_out out)) (.of_out outE)

end N21
#print axioms N21.tammes21_open
