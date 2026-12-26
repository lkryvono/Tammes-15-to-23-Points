import N22.Final
import N22.COut
import N22.CE
import N22.GenSearch
import N22.GenSearch8

/-! # 22 points: what is open after the searches and the certificates

Only `near`, the way from the triangulation of the reference to its neighbourhood, and for 21 points the theorem on 22 points. -/

namespace N22
open Tammes

theorem tammes22_open (near : ∀ c : ℝ, c ≤ 710306258579791 / 10 ^ 15 → SNear c0 c edges faces prod (2617 / 250000)) : Tammes22 :=
  tammes22_rest search search8 (Ends.cons (faces_end near) (.of_out out)) (.of_out outE)

end N22
#print axioms N22.tammes22_open
