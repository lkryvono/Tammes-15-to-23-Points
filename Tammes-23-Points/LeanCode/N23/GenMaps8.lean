import Tammes.GenShow
import N23.GenData8

/-! # The 114 triangulations with 23 vertices, one of them of degree 8, that the search leaves (written by work/C/genw/mkw8.py; readable copy: work/C/data/lefte23.txt) -/

set_option maxRecDepth 100000
noncomputable section
namespace N23
open Tammes Tammes.Gen

/-- the maps -/
def left8 : List (List (Triple 23)) := mapsFrom 23 HH8 0 nH8
/-- every map has 126 different darts with labels in `1 .. 23` -/
theorem good8 : goodHulls 23 HH8 nH8 0 = true := by decide +kernel

end N23
end
