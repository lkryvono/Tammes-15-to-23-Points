import Tammes.GenShow
import N22.GenData8

/-! # The 24 triangulations with 22 vertices, one of them of degree 8, that the search leaves (written by work/C/genw/mkw8.py; readable copy: work/C/data/lefte22.txt) -/

set_option maxRecDepth 100000
noncomputable section
namespace N22
open Tammes Tammes.Gen

/-- the maps -/
def left8 : List (List (Triple 22)) := mapsFrom 22 HH8 0 nH8
/-- every map has 120 different darts with labels in `1 .. 22` -/
theorem good8 : goodHulls 22 HH8 nH8 0 = true := by decide +kernel

end N22
end
