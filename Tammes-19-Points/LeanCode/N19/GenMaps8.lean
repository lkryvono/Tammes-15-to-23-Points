import Tammes.GenShow
import N19.GenData8

/-! # The 42 triangulations with 19 vertices, one of them of degree 8, that the search leaves (written by work/C/genw/mkw8.py; readable copy: work/C/data/lefte19.txt) -/

set_option maxRecDepth 100000
noncomputable section
namespace N19
open Tammes Tammes.Gen

/-- the maps -/
def left8 : List (List (Triple 19)) := mapsFrom 19 HH8 0 nH8
/-- every map has 102 different darts with labels in `1 .. 19` -/
theorem good8 : goodHulls 19 HH8 nH8 0 = true := by decide +kernel

end N19
end
