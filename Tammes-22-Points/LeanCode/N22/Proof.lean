import N22.Last
import N22.Near

/-! # 22 points: the theorem

Nothing is open any more: the searches are in `N22/GenSearch.lean` (degrees 4 to 7) and `N22/GenSearch8.lean` (one vertex of degree 8), the exclusion of the triangulations in `N22/COut.lean`
and `N22/CE.lean`, the way from the triangulation of the reference to its neighbourhood in `N22/Near.lean`, local uniqueness in `N22/Loc.lean`. "No 23 points" is in `N22/More.lean`. -/

namespace N22

/-- **The Tammes problem for 22 points** -/
theorem tammes22 : Tammes22 := tammes22_open near

end N22
#print axioms N22.tammes22
