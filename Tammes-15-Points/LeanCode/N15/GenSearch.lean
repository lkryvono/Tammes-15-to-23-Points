import N15.GenAll
import N15.Price

/-! # The search for 15 points: every hull is one of the triangulations of the list, or its mirror image is -/

namespace N15
open Tammes Tammes.Gen Finset

theorem gV_eq : ∀ i, 4 ≤ i ∧ i ≤ 7 → pV i = gV i := by
  rintro i ⟨h4, h7⟩; interval_cases i <;> decide +kernel
theorem gM_eq : ∀ i j k, 4 ≤ i ∧ i ≤ 7 → 4 ≤ j ∧ j ≤ 7 → 4 ≤ k ∧ k ≤ 7 → pM i j k = gM i j k := by
  rintro i j k ⟨h4, h7⟩ ⟨i4, i7⟩ ⟨j4, j7⟩; interval_cases i <;> interval_cases j <;> interval_cases k <;> decide +kernel

/-- **The search** -/
theorem search : SSearchD c0 4 7 (faces :: left) := by
  intro Y T R g s H deg cl
  have pr : Tammes.Gen.Prices T gV gM := by
    have := prices_sum H s
    unfold Tammes.Gen.Prices
    rw [sum_congr rfl fun v _ => (gV_eq _ (deg v)).symm, sum_congr rfl fun x _ => sum_congr rfl fun u _ => (gM_eq _ _ _ (deg x) (deg u) (deg (T.turn x u))).symm]
    exact this
  rw [← all_maps]
  exact found_all classes_found classes_all T H.sphere H.linked cl H.degsum deg pr

end N15
#print axioms N15.search
