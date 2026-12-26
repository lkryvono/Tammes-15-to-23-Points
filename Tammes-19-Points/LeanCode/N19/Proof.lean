import N19.Last
import N19.GenSearch
import N19.GenSearch8
import N19.Near

/-! # 19 points: the theorem

Nothing is open any more: the searches are in `N19/GenSearch.lean` (degrees 4 to 7), `N19/GenSearch8.lean` (one vertex of degree 8) and `N19/Del3.lean` (one vertex of degree 3), the exclusion
of the triangulations in `N19/COut.lean`, `N19/CE.lean`, `N19/CD.lean`, the way from the triangulation of the reference to its neighbourhood in `N19/Near.lean`, local uniqueness in
`N19/Loc.lean`. That there are no 20 points at this distance is the theorem for 20 points. -/

namespace N19

/-- **The Tammes problem for 19 points** -/
theorem tammes19 : Tammes19 := tammes19_open search search8 near

end N19
#print axioms N19.tammes19
