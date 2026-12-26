import N15.Final
import N15.COut
import N15.Near
import N16.Proof

/-! # 15 points: the theorem

Nothing is open any more: the search and the local uniqueness are in `N15/Final.lean`, the exclusion of the other triangulations in `N15/COut.lean`, the way from the triangulation
of the two references to their neighbourhoods in `N15/Near.lean` (tree of boxes `N15/KB0.lean`, its ends `N15/Ends.lean`). That there are no 16 points at this distance is the
theorem for 16 points. -/

namespace N15

/-- **The Tammes problem for 15 points** -/
theorem tammes15 : Tammes15 := tammes15_rest N16.tammes16 out near

end N15
#print axioms N15.tammes15
