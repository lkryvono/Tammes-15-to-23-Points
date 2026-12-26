import Tammes.GenShow
import N22.GenData
import N22.GenRef

/-! # The 1435 triangulations with 22 vertices that the search leaves

Map 0 is the triangulation `N22.faces` of the reference. The other 1434 maps are to be excluded one by one.
Written by work/C/genw/leftw.py; readable copy: work/C/data/leftw22.txt; the numeral `HH` is in N22/GenData.lean. -/

set_option maxRecDepth 100000
noncomputable section
namespace N22
open Tammes Tammes.Gen

/-- the maps 1 to 1434 -/
def left : List (List (Triple 22)) := mapsFrom 22 HH 1 1434
theorem map0 : mapOf 22 (hullAt (24 * fc 22) HH 0) = faces := by decide +kernel
theorem all_maps : mapsFrom 22 HH 0 nH = faces :: left := maps_cons map0

end N22
end
