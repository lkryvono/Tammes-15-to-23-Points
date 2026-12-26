import N23.GenData
import Tammes.WideColK

/-! # The test for finished states of the search with 23 vertices, for the engine with 28 labels (written by work/C/genw/widegen.py), Init only -/

noncomputable section
namespace N23
/-- the test for finished states: one of the stored maps, or colours for which the prices exclude the map -/
abbrev JW : List Nat → Nat → Bool := Tammes.Wide.colJ 23 Q VN HH nH
end N23
end
