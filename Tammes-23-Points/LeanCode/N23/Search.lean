import Tammes.MainDeg
import N23.Degrees

/-! # 23 points: the whole search from its two parts (worker E) -/

namespace N23
open Tammes Hull27

/-- **The whole search** from the search for the degrees 4 to 7 and the search from a vertex of degree 8 (part C) -/
theorem search_of {L L8 : List (List (Triple 23))} (a : SSearchD c0 4 7 L) (b : SSearch8 c0 L8) : SSearch c0 (L ++ L8) :=
  a.with8 b (fun H s => degrees H s) fun H s => clique H s

end N23
#print axioms N23.search_of
