import N15.Statement
import Tammes.Angles

/-! # The statement with angles

`angles`: the final statement about angular distances, from `Tammes15`, which speaks about inner products. Written by `work/a/st/mkangles.py`. -/

namespace N15
open Tammes Tammes.Angles
open scoped RealInnerProductSpace

theorem angles (h : Tammes15) :
    let V := EuclideanSpace ℝ (Fin 3)
    let table : Fin 18 → Fin 3 → ℤ := ![
      ![482650813282, 873354589561, 65574029388], ![-391267143188, 872880987155, 291528394714], ![87603500396, -974384317419, 207125152232],
      ![-149193199444, 804188620237, -575345159293], ![217200610730, 495353857610, 841099548478], ![-968644091695, 192085824199, 157580645280],
      ![912094152906, 145707106343, 383214946727], ![357766444803, -396279236927, 845556584360], ![-484205658369, -71976116223, 871988715005],
      ![-741534461658, -670618935608, 19921982271], ![93777519495, 42668410345, -994678432256], ![-132416403252, -756284404062, -640702580236],
      ![806936060998, -569175089241, -157778044257], ![-737994712008, -87512213844, -669107926627], ![820763770188, 263028332646, -507112344330],
      ![-347007803764, 722911800565, -597481474802], ![-534714253733, -268610472936, 801204768261], ![708184854312, -617338742401, -342588804915]]
    ∃ (d : ℝ) (x : Fin 18 → V),
      let A : Fin 15 → V := fun i => x (Fin.castLE (by decide) i)
      let B : Fin 15 → V := fun i => if i = 3 then x 15 else x (Fin.castLE (by decide) i)
      0 < d ∧ d < Real.pi / 2 ∧
      (592605902925044 / 10 ^ 15 : ℝ) ≤ Real.cos d ∧ Real.cos d ≤ (592605902925104 / 10 ^ 15 : ℝ) ∧
      (∀ i, ‖x i‖ = 1) ∧ (∀ i m, |x i m - (table i m : ℝ) / 10 ^ 12| < 1 / 10 ^ 11) ∧
      (∀ i j, i ≠ j → d ≤ InnerProductGeometry.angle (A i) (A j)) ∧ {p : Fin 15 × Fin 15 | p.1 < p.2 ∧ InnerProductGeometry.angle (A p.1) (A p.2) = d}.ncard = 30 ∧
      (∀ i j, i ≠ j → d ≤ InnerProductGeometry.angle (B i) (B j)) ∧ {p : Fin 15 × Fin 15 | p.1 < p.2 ∧ InnerProductGeometry.angle (B p.1) (B p.2) = d}.ncard = 30 ∧
      (¬ ∃ (R : V ≃ₗᵢ[ℝ] V) (σ : Equiv.Perm (Fin 15)), ∀ i, A i = R (B (σ i))) ∧
      ∀ Y : Fin 15 → V, (∀ i, ‖Y i‖ = 1) →
        (∃ i j, i ≠ j ∧ InnerProductGeometry.angle (Y i) (Y j) ≤ d) ∧
        ((∀ i j, i ≠ j → d ≤ InnerProductGeometry.angle (Y i) (Y j)) ↔
          ∃ (R : V ≃ₗᵢ[ℝ] V) (σ : Equiv.Perm (Fin 15)), (∀ i, Y i = R (A (σ i))) ∨ ∀ i, Y i = R (B (σ i))) := by
  intro V' tab
  obtain ⟨c, x, lo, hi, sph, tb, sA, nA, sB, nB, no, un⟩ := h
  have c0 : 0 < c := by linarith [show (0 : ℝ) < 592605902925044 / 10 ^ 15 by norm_num]
  have c1 : c < 1 := by linarith [show (592605902925104 / 10 ^ 15 : ℝ) < 1 by norm_num]
  have cd : Real.cos (Real.arccos c) = c := Real.cos_arccos (by linarith) c1.le
  refine ⟨Real.arccos c, x, Real.arccos_pos.mpr c1, Real.arccos_lt_pi_div_two.mpr c0, by rw [cd]; exact lo, by rw [cd]; exact hi, sph, tb, (sep_iff c0 c1 sA.1).mpr sA,
    (congrArg Set.ncard (contacts c0 c1 sA.1)).trans nA, (sep_iff c0 c1 sB.1).mpr sB, (congrArg Set.ncard (contacts c0 c1 sB.1)).trans nB, no,
    fun Y hY => ⟨exists_pair c0 c1 hY fun s => ?_, (sep_iff c0 c1 hY).trans ⟨fun s => ?_, ?_⟩⟩⟩
  · rcases un Y s with co | co
    · exact pair_le c0 c1 hY (exists_contact nA (by norm_num)) co
    · exact pair_le c0 c1 hY (exists_contact nB (by norm_num)) co
  · rcases un Y s with ⟨R, σ, e⟩ | ⟨R, σ, e⟩
    · exact ⟨R, σ, Or.inl e⟩
    · exact ⟨R, σ, Or.inr e⟩
  · rintro ⟨R, σ, e | e⟩
    · exact Sep.congruent sA ⟨R, σ, e⟩
    · exact Sep.congruent sB ⟨R, σ, e⟩

end N15
