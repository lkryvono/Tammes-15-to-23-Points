import N21.GenData8
import Tammes.WideColK

/-! # The test for finished states of the search with 21 vertices, for the engine with 28 labels (written by work/C/genw/widegen.py), Init only -/

noncomputable section
namespace N21
/-- the test for finished states: one of the stored maps, or colours for which the prices exclude the map -/
abbrev J8W : List Nat → Nat → Bool := Tammes.Wide.colJ 21 Q VN HH8 nH8
end N21
end
