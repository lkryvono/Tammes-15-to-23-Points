import N16.Statement
import Tammes.Angles

/-! # The statement with angles

`angles`: the final statement about angular distances, from `Tammes16`, which speaks about inner products. Written by `work/a/st/mkangles.py`. -/

namespace N16
open Tammes Tammes.Angles
open scoped RealInnerProductSpace

theorem angles (h : Tammes16) :
    let V := EuclideanSpace ℝ (Fin 3)
    let table : Fin 16 → Fin 3 → ℤ := ![
      ![-340664899565, 837953449079, 426358350898], ![-688913109338, 492566639996, -531767649397], ![991198375250, 50043913678, 122561770570],
      ![-102028006009, -951243493386, -291077485012], ![534414214597, 763805759766, 361942272449], ![676890515287, 376838609030, -632306802951],
      ![534341002007, -490299398319, -688539173600], ![-727749256304, -640590587325, 244999427305], ![638054368322, -756318618291, 144460273751],
      ![-703207749390, -385438730474, -597441081822], ![52890673383, 933139148736, -355603579516], ![-66838741374, 75505364592, -994902770410],
      ![-940339634234, 213708064617, 264745605076], ![-2031932366, -669387170441, 742910955162], ![509531646948, 37784679714, 859621904524],
      ![-365547467213, 111932369028, 924037982974]]
    ∃ (d : ℝ) (X : Fin 16 → V), 0 < d ∧ d < Real.pi / 2 ∧
      (612294616482666 / 10 ^ 15 : ℝ) ≤ Real.cos d ∧ Real.cos d ≤ (612294616482727 / 10 ^ 15 : ℝ) ∧
      (∀ i, ‖X i‖ = 1) ∧ (∀ i j, i ≠ j → d ≤ InnerProductGeometry.angle (X i) (X j)) ∧
      (∀ i m, |X i m - (table i m : ℝ) / 10 ^ 12| < 1 / 10 ^ 11) ∧
      {p : Fin 16 × Fin 16 | p.1 < p.2 ∧ InnerProductGeometry.angle (X p.1) (X p.2) = d}.ncard = 32 ∧
      ∀ Y : Fin 16 → V, (∀ i, ‖Y i‖ = 1) →
        (∃ i j, i ≠ j ∧ InnerProductGeometry.angle (Y i) (Y j) ≤ d) ∧
        ((∀ i j, i ≠ j → d ≤ InnerProductGeometry.angle (Y i) (Y j)) ↔
          ∃ (R : V ≃ₗᵢ[ℝ] V) (σ : Equiv.Perm (Fin 16)), ∀ i, Y i = R (X (σ i))) := by
  intro V' tab
  obtain ⟨c, X, lo, hi, sep, tb, con, un⟩ := h
  have c0 : 0 < c := by linarith [show (0 : ℝ) < 612294616482666 / 10 ^ 15 by norm_num]
  have c1 : c < 1 := by linarith [show (612294616482727 / 10 ^ 15 : ℝ) < 1 by norm_num]
  have cd : Real.cos (Real.arccos c) = c := Real.cos_arccos (by linarith) c1.le
  refine ⟨Real.arccos c, X, Real.arccos_pos.mpr c1, Real.arccos_lt_pi_div_two.mpr c0, by rw [cd]; exact lo, by rw [cd]; exact hi, sep.1, (sep_iff c0 c1 sep.1).mpr sep, tb,
    (congrArg Set.ncard (contacts c0 c1 sep.1)).trans con, fun Y hY => ⟨exists_pair c0 c1 hY fun s =>
      pair_le c0 c1 hY (exists_contact con (by norm_num)) (un Y s), (sep_iff c0 c1 hY).trans ⟨un Y, Sep.congruent sep⟩⟩⟩

end N16
