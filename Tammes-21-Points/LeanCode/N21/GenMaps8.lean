import Tammes.GenShow
import N21.GenData8

/-! # The 43 triangulations with 21 vertices, one of them of degree 8, that the search leaves (written by work/C/genw/mkw8.py; readable copy: work/C/data/lefte21.txt) -/

set_option maxRecDepth 100000
noncomputable section
namespace N21
open Tammes Tammes.Gen

/-- the maps -/
def left8 : List (List (Triple 21)) := mapsFrom 21 HH8 0 nH8
/-- every map has 114 different darts with labels in `1 .. 21` -/
theorem good8 : goodHulls 21 HH8 nH8 0 = true := by decide +kernel

end N21
end
