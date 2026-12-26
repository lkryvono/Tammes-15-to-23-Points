import Tammes.GenShow
import N19.GenData
import N19.GenRef

/-! # The 1554 triangulations with 19 vertices that the search leaves

Map 0 is the triangulation `N19.faces` of the reference. The other 1553 maps are to be excluded one by one.
Written by work/C/genw/leftw.py; readable copy: work/C/data/leftw19.txt; the numeral `HH` is in N19/GenData.lean. -/

set_option maxRecDepth 100000
noncomputable section
namespace N19
open Tammes Tammes.Gen

/-- the maps 1 to 1553 -/
def left : List (List (Triple 19)) := mapsFrom 19 HH 1 1553
theorem map0 : mapOf 19 (hullAt (24 * fc 19) HH 0) = faces := by decide +kernel
theorem all_maps : mapsFrom 19 HH 0 nH = faces :: left := maps_cons map0

end N19
end
