import N19.Final
import N19.COut
import N19.CE
import N19.CD

/-! # 19 points: what is open after the certificates

All triangulations of the three lists except that of the reference are excluded (`out`, `outE`, `outD`). Open are the two searches (part C) and `near`, the way from the triangulation of the
reference to its neighbourhood (parts E and D). -/

namespace N19
open Tammes

theorem tammes19_open (search : SSearchD c0 4 7 (faces :: left)) (search8 : SSearch8 c0 left8)
    (near : ∀ c : ℝ, c ≤ 673116887560151 / 10 ^ 15 → SNear c0 c edgesM faces prodM (67 / 10000)) : Tammes19 :=
  tammes19_rest search search8 (Ends.cons (faces_end near) (.of_out out)) (.of_out outE) (.of_out outD)

end N19
#print axioms N19.tammes19_open
