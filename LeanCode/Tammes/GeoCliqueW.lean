import Tammes.GeoClique

/-! # Every 3-cycle of edges is a tile: with a weaker bound for the angles (worker A)

`cliqueW` is `IsHull.clique` of `Tammes/GeoClique.lean` with the condition `.568 ≤ a1` in place of `.57 ≤ a1` (`CliqueNumW` in place of `CliqueNum`); 23 points need it
(`a1 = 37261 / 65536 = .56856`). Three angles `a1` are still more than `π / 2 + .1332`, and `sin .1332 > .13` is all that the proof uses (X4, cert/work/x4/SECOND.md). The rest of
the proof is the same. It is a file of its own so that the finished package for 17 points does not change. -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace Tammes
open Hull27
variable {N : ℕ}

/-- the numerical conditions; they hold for 15 to 23 points -/
structure CliqueNumW (c0 a1 l b : ℝ) : Prop where
  c00 : 0 ≤ c0
  c01 : c0 < 1
  lo : 35 / 100 ≤ c0 ^ 2
  sl : 1 - c0 ≤ l
  a : 568 / 1000 ≤ a1
  ab : 10472 / 10000 ≤ a1 + (l * (c0 / (1 - c0)) - b)

theorem CliqueNum.weak {c0 a1 l b : ℝ} (h : CliqueNum c0 a1 l b) : CliqueNumW c0 a1 l b := ⟨h.c00, h.c01, h.lo, h.sl, by linarith [h.a], h.ab⟩

namespace IsHull
open Turn Hull27.Atlas
variable {T : Atlas N} {c0 : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ}

/-- the cosine law with the bounds for the three angles is contradictory -/
theorem numbersW {a s P Q W A B C : ℝ} (ab : 10472 / 10000 ≤ a + s) (a0 : 568 / 1000 ≤ a)
    (hP : -(3 / 10) < P) (hQ : -(3 / 10) < Q) (hW : -(3 / 10) < W) (P1 : P < 1) (Q1 : Q < 1) (W1 : W < 1)
    (hA : A ≤ Real.pi) (hB : B ≤ Real.pi) (hC : C ≤ Real.pi)
    (cA : W - P * Q = √((1 - P ^ 2) * (1 - Q ^ 2)) * Real.cos A) (cB : P - Q * W = √((1 - Q ^ 2) * (1 - W ^ 2)) * Real.cos B)
    (cC : Q - W * P = √((1 - W ^ 2) * (1 - P ^ 2)) * Real.cos C) (A3 : 3 * a ≤ A) (B3 : 3 * a ≤ B) (C3 : 3 * a ≤ C)
    (bA : P ≤ 0 → Q ≤ 0 → a + (s - P) + (s - Q) ≤ A) (bB : Q ≤ 0 → W ≤ 0 → a + (s - Q) + (s - W) ≤ B)
    (bC : W ≤ 0 → P ≤ 0 → a + (s - W) + (s - P) ≤ C) : False := by
  have M : (0 : ℝ) ≤ 1 - (3 / 10) ^ 2 := by norm_num
  have q0 : (3 / 10 : ℝ) ^ 2 < 13 / 100 * (1 - (3 / 10) ^ 2) := by norm_num
  have k0 : (0 : ℝ) ≤ 13 / 100 := by norm_num
  have cs {X : ℝ} (h : 3 * a ≤ X) (hX : X ≤ Real.pi) : Real.cos X ≤ -(13 / 100) := by
    have := cos_big (d := 1332 / 10000) (by norm_num) (by norm_num) (by linarith) hX
    norm_num at this ⊢; linarith
  have up {X r : ℝ} (r0 : 0 ≤ r) (h : 3 * a ≤ X) (hX : X ≤ Real.pi) : r * Real.cos X ≤ -(13 / 100) * r := by
    rw [mul_comm (-(13 / 100) : ℝ)]; exact mul_le_mul_of_nonneg_left (cs h hX) r0
  have eA := cA.trans_le (up (Real.sqrt_nonneg _) A3 hA)
  have eB := cB.trans_le (up (Real.sqrt_nonneg _) B3 hB)
  have eC := cC.trans_le (up (Real.sqrt_nonneg _) C3 hC)
  have mx : (P ≤ W ∧ Q ≤ W) ∨ (Q ≤ P ∧ W ≤ P) ∨ (W ≤ Q ∧ P ≤ Q) := by
    rcases le_total P W with h1 | h1
    · rcases le_total Q W with h2 | h2
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr (Or.inr ⟨h2, h1.trans h2⟩)
    · rcases le_total P Q with h2 | h2
      · exact Or.inr (Or.inr ⟨h1.trans h2, h2⟩)
      · exact Or.inr (Or.inl ⟨h2, h1⟩)
  rcases mx with ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩
  · have n := max_neg M k0 q0 hP hQ P1 eA x y
    exact numbers_max ab hP hQ (x.trans n) (y.trans n) x y hA cA A3 (bA (x.trans n) (y.trans n))
  · have n := max_neg M k0 q0 hQ hW Q1 eB x y
    exact numbers_max ab hQ hW (x.trans n) (y.trans n) x y hB cB B3 (bB (x.trans n) (y.trans n))
  · have n := max_neg M k0 q0 hW hP W1 eC x y
    exact numbers_max ab hW hP (x.trans n) (y.trans n) x y hC cC C3 (bC (x.trans n) (y.trans n))

/-- **Every 3-cycle of edges is a tile**, if all degrees are at least 4. -/
theorem cliqueW (H : IsHull T c0 Y R g) (S : Sep c0 Y) (deg : ∀ v, 4 ≤ (T.nbr v).card) {a1 l b : ℝ} (B : CliqueTiles c0 a1 l b)
    (n : CliqueNumW c0 a1 l b) (x u y : Fin N) (h1 : T.edge x u) (h2 : T.edge u y) (h3 : T.edge y x) : T.Tri x u y ∨ T.Tri y u x := by
  obtain ⟨e, he, ori⟩ := H.ori
  have r := H.reg
  have s := S.1
  -- no bad triangle
  have key : ∀ x u z, ¬ Bad T Y e x u z := by
    by_contra q
    push_neg at q
    obtain ⟨x0, u0, z0, h0⟩ := q
    obtain ⟨⟨x, u, z⟩, hp, least⟩ := (univ.filter fun p : Fin N × Fin N × Fin N => Bad T Y e p.1 p.2.1 p.2.2).exists_min_image
      (fun p => size Y p.1 p.2.1 p.2.2) ⟨(x0, u0, z0), by simpa using h0⟩
    simp only [mem_filter, mem_univ, true_and, Prod.forall] at hp least
    -- the three corners
    have at_corner {x u z : Fin N} (h : Bad T Y e x u z) (sz : ∀ a b c, Bad T Y e a b c → size Y x u z ≤ size Y a b c) :
        a1 + (l * ((c0 - ⟪Y u, Y x⟫) / (1 - c0)) - b) + (l * ((c0 - ⟪Y u, Y z⟫) / (1 - c0)) - b) ≤ ang (Y u) (Y x) (Y z) ∧
        3 * a1 ≤ ang (Y u) (Y x) (Y z) ∧ ang (Y u) (Y x) (Y z) ≤ Real.pi ∧
        ⟪Y x, Y z⟫ - ⟪Y u, Y x⟫ * ⟪Y u, Y z⟫ = √((1 - ⟪Y u, Y x⟫ ^ 2) * (1 - ⟪Y u, Y z⟫ ^ 2)) * Real.cos (ang (Y u) (Y x) (Y z)) := by
      obtain ⟨w, hw⟩ := r.pre h.uz
      have xz : x ≠ z := (r.ne h.zx).symm
      have yz : T.turn x u ≠ z := fun q => h.no (q ▸ r.corner h.xu)
      have sp := (H.split s he ori ⟨h.xu, rfl⟩ hw xz yz h.d).2.2
      have ch := H.chain s he ori h.xu (r.rev h.uz) xz h.d
      rcases sp with ⟨two, _⟩ | ⟨v, hv, le⟩
      · obtain ⟨y, hy, lt⟩ := shrink H S B deg he ori h two
        exact absurd (sz _ _ _ hy) (not_le.mpr lt)
      · have f1 := H.crn_first S B h.xu
        have f2 := H.crn_last S B hw
        have g1 := H.crn_lo S B h.xu
        have g2 := H.crn_lo S B hv
        have g3 := H.crn_lo S B hw.edge
        obtain ⟨m, hm, _, A, le'⟩ := ch
        have D := H.orb_dir s he ori h.xu (m + 1)
        rw [hm, ← A] at D
        refine ⟨by linarith, by linarith, le', ?_⟩
        have := D.c
        rw [rr, rr, ← Real.sqrt_mul (cs_nonneg (s u) (s x)), cs_self (s x), cs_self (s z)] at this
        exact this
    have c1 := at_corner hp least
    have c2 := at_corner hp.rot fun a b c h => by rw [size_rot]; exact least a b c h
    have c3 := at_corner hp.rot.rot fun a b c h => by rw [size_rot, size_rot]; exact least a b c h
    have lo {a b : Fin N} (h : T.edge a b) : -(3 / 10) < ⟪Y a, Y b⟫ := by linarith [H.prod_lo n.c00 h, n.lo]
    have hi {a b : Fin N} (h : T.edge a b) : ⟪Y a, Y b⟫ < 1 := (S.2 _ _ (r.ne h)).trans_lt n.c01
    -- a side with a product `p ≤ 0`: the slope of the bound is at least 1
    have sl {p : ℝ} (hp : p ≤ 0) : (l * (c0 / (1 - c0)) - b) - p ≤ l * ((c0 - p) / (1 - c0)) - b := by
      have c1 : 0 < 1 - c0 := by linarith [n.c01]
      have e : l * ((c0 - p) / (1 - c0)) = l * (c0 / (1 - c0)) + l / (1 - c0) * -p := by field_simp; ring
      have f : 1 ≤ l / (1 - c0) := (one_le_div c1).mpr n.sl
      nlinarith
    have c2' := c2.2.2.2
    have c3' := c3.2.2.2
    have b2 := c2.1
    have b3 := c3.1
    rw [real_inner_comm (Y u) (Y z), real_inner_comm (Y x) (Y z)] at c2' b2
    rw [real_inner_comm (Y u) (Y x)] at c3' b3
    rw [real_inner_comm (Y u) (Y z)] at c3'
    exact numbersW n.ab n.a (lo (r.rev hp.xu)) (lo hp.uz) (lo (r.rev hp.zx)) (hi (r.rev hp.xu)) (hi hp.uz) (hi (r.rev hp.zx))
      c1.2.2.1 c2.2.2.1 c3.2.2.1 c1.2.2.2 c2' c3' c1.2.1 c2.2.1 c3.2.1 (fun p q => by linarith [sl p, sl q, c1.1])
      (fun p q => by linarith [sl p, sl q]) (fun p q => by linarith [sl p, sl q])
  by_cases t : T.Tri x u y
  · exact Or.inl t
  by_cases t' : T.Tri y u x
  · exact Or.inr t'
  exfalso
  rcases le_total 0 (e * det3 (Y x) (Y u) (Y y)) with d | d
  · exact key x u y ⟨h1, h2, h3, t, d⟩
  · exact key y u x ⟨r.rev h2, r.rev h1, r.rev h3, t', by
      have : det3 (Y y) (Y u) (Y x) = -det3 (Y x) (Y u) (Y y) := by unfold det3; ring
      rw [this]; linarith⟩

end IsHull
end Tammes
#print axioms Tammes.IsHull.cliqueW
