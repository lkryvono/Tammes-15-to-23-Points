import Tammes.GenShow
import N23.GenData
import N23.GenRef

/-! # The 5302 triangulations with 23 vertices that the search leaves

Map 0 is the triangulation `N23.faces` of the reference. The other 5301 maps are to be excluded one by one.
Written by work/C/genw/leftw.py; readable copy: work/C/data/leftw23.txt; the numeral `HH` is in N23/GenData.lean. -/

set_option maxRecDepth 100000
noncomputable section
namespace N23
open Tammes Tammes.Gen

/-- the maps 1 to 5301 -/
def left : List (List (Triple 23)) := mapsFrom 23 HH 1 5301
theorem map0 : mapOf 23 (hullAt (24 * fc 23) HH 0) = faces := by decide +kernel
theorem all_maps : mapsFrom 23 HH 0 nH = faces :: left := maps_cons map0

end N23
end
