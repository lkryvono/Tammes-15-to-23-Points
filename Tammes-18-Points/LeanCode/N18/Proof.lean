import N18.Final
import N18.COut
import N18.Leaf

/-! # 18 points: the theorem

Nothing is open any more: the search and the local uniqueness are in `N18/Final.lean`, the exclusion of the other triangulations in
`N18/COut.lean`, the way from the triangulation of the reference to its neighbourhood in `N18/Leaf.lean`. -/

namespace N18

/-- **The Tammes problem for 18 points** -/
theorem tammes18 : Tammes18 := tammes18_rest out near

end N18
#print axioms N18.tammes18
