import Tammes.GenShow
import N21.GenData
import N21.GenRef

/-! # The 1934 triangulations with 21 vertices that the search leaves

Map 0 is the triangulation `N21.faces` of the reference. The other 1933 maps are to be excluded one by one.
Written by work/C/genw/leftw.py; readable copy: work/C/data/leftw21.txt; the numeral `HH` is in N21/GenData.lean. -/

set_option maxRecDepth 100000
noncomputable section
namespace N21
open Tammes Tammes.Gen

/-- the maps 1 to 1933 -/
def left : List (List (Triple 21)) := mapsFrom 21 HH 1 1933
theorem map0 : mapOf 21 (hullAt (24 * fc 21) HH 0) = faces := by decide +kernel
theorem all_maps : mapsFrom 21 HH 0 nH = faces :: left := maps_cons map0

end N21
end
