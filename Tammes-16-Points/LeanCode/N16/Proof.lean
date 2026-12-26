import N16.Final
import N16.COut

/-! # 16 points: the theorem

Nothing is open any more: the search and the local uniqueness are in `N16/Final.lean`, the exclusion of the other triangulations and the way from the triangulation of
the reference to its neighbourhood in `N16/COut.lean`. -/

namespace N16

/-- **The Tammes problem for 16 points** -/
theorem tammes16 : Tammes16 := tammes16_rest out near

end N16
#print axioms N16.tammes16
