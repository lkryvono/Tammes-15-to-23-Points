import N20.Final
import N20.COut

/-! # 20 points: the theorem

Nothing is open any more: the search and the local uniqueness are in `N20/Final.lean`, the exclusion of the other triangulations and the way from the triangulation of
the reference to its neighbourhood in `N20/COut.lean`. -/

namespace N20

/-- **The Tammes problem for 20 points** -/
theorem tammes20 : Tammes20 := tammes20_rest out near

end N20
#print axioms N20.tammes20
