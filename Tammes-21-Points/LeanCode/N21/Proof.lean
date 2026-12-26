import N21.Last
import N21.Near
import N22.Proof

/-! # 21 points: the theorem

Nothing is open any more: the searches are in `N21/GenSearch.lean` (degrees 4 to 7) and `N21/GenSearch8.lean` (one vertex of degree 8), the exclusion of the triangulations in `N21/COut.lean`
and `N21/CE.lean`, the way from the triangulation of the reference to its neighbourhood in `N21/Near.lean`, local uniqueness in `N21/Loc.lean`. That there are no 22 points at this distance is the theorem for 22 points. -/

namespace N21

/-- **The Tammes problem for 21 points** -/
theorem tammes21 : Tammes21 := tammes21_open N22.tammes22 near

end N21
#print axioms N21.tammes21
