import N18.Statement
import Tammes.Angles

/-! # The statement with angles

`angles`: the final statement about angular distances, from `Tammes18`, which speaks about inner products. Written by `work/a/st/mkangles.py`. -/

namespace N18
open Tammes Tammes.Angles
open scoped RealInnerProductSpace

theorem angles (h : Tammes18) :
    let V := EuclideanSpace ℝ (Fin 3)
    let table : Fin 18 → Fin 3 → ℤ := ![
      ![-588102305073, 167575111703, 791235907113], ![651444848015, 341099581126, -677695127436], ![163866757319, -937841646122, 305942368176],
      ![766579367751, -391768279416, 508796313058], ![179806189189, -831658928453, -525369547132], ![41518370434, -368409858384, 928735915728],
      ![-630009672893, -684529746179, -366751739816], ![-709571872000, 80458841308, -700024380520], ![-603748592073, -643837112446, 470065325467],
      ![939541648789, 324528580749, 109282617411], ![386387108898, 916155667345, -106601103506], ![862451287186, -388917210631, -323915390969],
      ![44200312936, -146139465754, -988276069166], ![-669247858731, 735734604493, -103932166991], ![480129401219, 336004949396, 810294040498],
      ![-996549144540, -13219142640, 81945450051], ![-140511840811, 830110304341, 539604767602], ![-116741164565, 672232234281, -731078192596]]
    ∃ (d : ℝ) (X : Fin 18 → V), 0 < d ∧ d < Real.pi / 2 ∧
      (648695832223016 / 10 ^ 15 : ℝ) ≤ Real.cos d ∧ Real.cos d ≤ (648695832223217 / 10 ^ 15 : ℝ) ∧
      (∀ i, ‖X i‖ = 1) ∧ (∀ i j, i ≠ j → d ≤ InnerProductGeometry.angle (X i) (X j)) ∧
      (∀ i m, |X i m - (table i m : ℝ) / 10 ^ 12| < 1 / 10 ^ 11) ∧
      {p : Fin 18 × Fin 18 | p.1 < p.2 ∧ InnerProductGeometry.angle (X p.1) (X p.2) = d}.ncard = 34 ∧
      ∀ Y : Fin 18 → V, (∀ i, ‖Y i‖ = 1) →
        (∃ i j, i ≠ j ∧ InnerProductGeometry.angle (Y i) (Y j) ≤ d) ∧
        ((∀ i j, i ≠ j → d ≤ InnerProductGeometry.angle (Y i) (Y j)) ↔
          ∃ (R : V ≃ₗᵢ[ℝ] V) (σ : Equiv.Perm (Fin 18)), ∀ i, Y i = R (X (σ i))) := by
  intro V' tab
  obtain ⟨c, X, lo, hi, sep, tb, con, un⟩ := h
  have c0 : 0 < c := by linarith [show (0 : ℝ) < 648695832223016 / 10 ^ 15 by norm_num]
  have c1 : c < 1 := by linarith [show (648695832223217 / 10 ^ 15 : ℝ) < 1 by norm_num]
  have cd : Real.cos (Real.arccos c) = c := Real.cos_arccos (by linarith) c1.le
  refine ⟨Real.arccos c, X, Real.arccos_pos.mpr c1, Real.arccos_lt_pi_div_two.mpr c0, by rw [cd]; exact lo, by rw [cd]; exact hi, sep.1, (sep_iff c0 c1 sep.1).mpr sep, tb,
    (congrArg Set.ncard (contacts c0 c1 sep.1)).trans con, fun Y hY => ⟨exists_pair c0 c1 hY fun s =>
      pair_le c0 c1 hY (exists_contact con (by norm_num)) (un Y s), (sep_iff c0 c1 hY).trans ⟨un Y, Sep.congruent sep⟩⟩⟩

end N18
