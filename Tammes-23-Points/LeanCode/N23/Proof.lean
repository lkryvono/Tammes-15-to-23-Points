import N23.Final
import N23.Ends
import N23.GenSearch
import N23.GenSearch8

/-! # 23 points: the theorem

Nothing is open any more: the searches are in `N23/GenSearch.lean` (degrees 4 to 7) and `N23/GenSearch8.lean` (one vertex of degree 8); `N23/Ends.lean` shows for every triangulation of their
lists that it is impossible, or that the configuration is the reference; local uniqueness is in `N23/Loc.lean`, "no 24 points" in `N23/More.lean`. -/

namespace N23

/-- **The Tammes problem for 23 points** -/
theorem tammes23 : Tammes23 := tammes23_rest search search8 ends ends8

end N23
#print axioms N23.tammes23
