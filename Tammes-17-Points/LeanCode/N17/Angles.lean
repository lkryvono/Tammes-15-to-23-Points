import N17.Statement
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Data.Set.Card

/-! # The statement with angles

`angles`: the statement of `Showcase17.lean`, which speaks about angular distances, from `Tammes17`, which speaks about inner products. -/

namespace N17
open Tammes
open scoped RealInnerProductSpace

theorem angle_eq {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : InnerProductGeometry.angle x y = Real.arccos ⟪x, y⟫ := by
  unfold InnerProductGeometry.angle; rw [hx, hy]; norm_num

theorem abs_inner_le {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : -1 ≤ ⟪x, y⟫ ∧ ⟪x, y⟫ ≤ 1 := by
  have := abs_real_inner_le_norm x y
  rw [hx, hy, one_mul] at this
  exact abs_le.mp this

theorem angles (h : Tammes17) :
    let V := EuclideanSpace ℝ (Fin 3)
    let table : Fin 17 → Fin 3 → ℤ := ![
      ![76335599920, 750924354135, 655961500815], ![-606921978626, -320051460711, -727470119220],
      ![-361834198730, 929974932052, -64981831187], ![409504691956, -2134257462, 912305514732],
      ![901766173956, -326753403629, 282931052952], ![-363499568326, -379607224004, 850744626378],
      ![-866128789449, -474724097172, 156390382225], ![397192279616, 798293379996, -452731678225],
      ![-326937199078, 491794961929, -807000485304], ![875384414228, 80955442740, -476600822090],
      ![208089897924, -166189500993, -963887775699], ![-928627636458, 298701636581, -220063729656],
      ![242566800523, -853571119523, 461061483101], ![563054161888, -719838364407, -405959037230],
      ![808141941784, 530188028356, 256529250803], ![-699190898015, 376712764889, 607634413856],
      ![-254633195823, -937122802014, -238668786250]]
    ∃ (d : ℝ) (X : Fin 17 → V), 0 < d ∧ d < Real.pi / 2 ∧
      (628094415069992 / 10 ^ 15 : ℝ) ≤ Real.cos d ∧ Real.cos d ≤ (628094415070052 / 10 ^ 15 : ℝ) ∧
      (∀ i, ‖X i‖ = 1) ∧ (∀ i j, i ≠ j → d ≤ InnerProductGeometry.angle (X i) (X j)) ∧
      (∀ i m, |X i m - (table i m : ℝ) / 10 ^ 12| < 1 / 10 ^ 11) ∧
      {p : Fin 17 × Fin 17 | p.1 < p.2 ∧ InnerProductGeometry.angle (X p.1) (X p.2) = d}.ncard = 34 ∧
      ∀ Y : Fin 17 → V, (∀ i, ‖Y i‖ = 1) →
        (∃ i j, i ≠ j ∧ InnerProductGeometry.angle (Y i) (Y j) ≤ d) ∧
        ((∀ i j, i ≠ j → d ≤ InnerProductGeometry.angle (Y i) (Y j)) ↔
          ∃ (R : V ≃ₗᵢ[ℝ] V) (σ : Equiv.Perm (Fin 17)), ∀ i, Y i = R (X (σ i))) := by
  intro V' tab
  obtain ⟨c, X, lo, hi, sep, tb, con, un⟩ := h
  have c0 : 0 < c := by linarith [show (0 : ℝ) < 628094415069992 / 10 ^ 15 by norm_num]
  have c1 : c < 1 := by linarith [show (628094415070052 / 10 ^ 15 : ℝ) < 1 by norm_num]
  have cd : Real.cos (Real.arccos c) = c := Real.cos_arccos (by linarith) c1.le
  have le {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : Real.arccos c ≤ InnerProductGeometry.angle x y ↔ ⟪x, y⟫ ≤ c := by
    rw [angle_eq hx hy]
    exact Real.strictAntiOn_arccos.le_iff_ge ⟨by linarith, c1.le⟩ (abs_inner_le hx hy)
  have ge {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : InnerProductGeometry.angle x y ≤ Real.arccos c ↔ c ≤ ⟪x, y⟫ := by
    rw [angle_eq hx hy]
    exact Real.strictAntiOn_arccos.le_iff_ge (abs_inner_le hx hy) ⟨by linarith, c1.le⟩
  have eq {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : InnerProductGeometry.angle x y = Real.arccos c ↔ ⟪x, y⟫ = c := by
    rw [le_antisymm_iff, le hx hy, ge hx hy, le_antisymm_iff, and_comm]
  have set : {p : Fin 17 × Fin 17 | p.1 < p.2 ∧ InnerProductGeometry.angle (X p.1) (X p.2) = Real.arccos c}
      = {p : Fin 17 × Fin 17 | p.1 < p.2 ∧ ⟪X p.1, X p.2⟫ = c} := by
    ext p; exact and_congr_right fun _ => eq (sep.1 _) (sep.1 _)
  refine ⟨Real.arccos c, X, Real.arccos_pos.mpr c1, Real.arccos_lt_pi_div_two.mpr c0, by rw [cd]; exact lo, by rw [cd]; exact hi, sep.1,
    fun i j e => (le (sep.1 i) (sep.1 j)).mpr (sep.2 i j e), tb, by rw [set]; exact con, fun Y hY => ?_⟩
  have iff : (∀ i j, i ≠ j → Real.arccos c ≤ InnerProductGeometry.angle (Y i) (Y j)) ↔ Congruent Y X := by
    refine ⟨fun h => un Y ⟨hY, fun i j e => (le (hY i) (hY j)).mp (h i j e)⟩, fun ⟨R, σ, e⟩ i j ne => ?_⟩
    rw [le (hY i) (hY j), e, e, LinearIsometryEquiv.inner_map_map]
    exact sep.2 _ _ (σ.injective.ne ne)
  refine ⟨?_, iff⟩
  by_contra no
  push Not at no
  obtain ⟨R, σ, e⟩ := iff.mp fun i j ne => (no i j ne).le
  -- the reference has a pair with inner product `c`
  obtain ⟨p, hp⟩ : {p : Fin 17 × Fin 17 | p.1 < p.2 ∧ ⟪X p.1, X p.2⟫ = c}.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]; intro h; rw [h, Set.ncard_empty] at con; omega
  have n := no (σ.symm p.1) (σ.symm p.2) (σ.symm.injective.ne hp.1.ne)
  have := (ge (hY (σ.symm p.1)) (hY (σ.symm p.2))).not.mp (not_le.mpr n)
  rw [e, e, LinearIsometryEquiv.inner_map_map, σ.apply_symm_apply, σ.apply_symm_apply, hp.2] at this
  exact this le_rfl

end N17
