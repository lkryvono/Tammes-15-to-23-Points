import Tammes.GeoCliqueW

/-! # 3-cycles of edges when one vertex has degree 3 (worker E)

`clique3` is `cliqueW` (worker A) for a triangulation in which one vertex `C` may have degree 3: the only 3-cycles that are not tiles consist of the three neighbours of `C`.
The proof is that of A; the smallest bad triangle is taken among those that do not bound the star of `C`. If two tiles at a corner are cut off, the new triangle is a tile
(then the old one bounded the star of `C`) or bounds the star of `C` (then a neighbour of `C` has degree 4). Argument by worker X4. -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace Tammes
open Hull27
variable {N : ℕ}

namespace IsHull
open Turn Hull27.Atlas
variable {T : Atlas N} {c0 : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ}

/-- a bad triangle whose left side is not the star of `C` -/
def Bad3 (T : Atlas N) (Y : Fin N → V) (e : ℝ) (C x u z : Fin N) : Prop := Bad T Y e x u z ∧ ¬ (T.Tri x u C ∧ T.Tri u z C ∧ T.Tri z x C)
theorem Bad3.rot {e : ℝ} {C x u z : Fin N} (h : Bad3 T Y e C x u z) : Bad3 T Y e C u z x := ⟨h.1.rot, fun q => h.2 ⟨q.2.2, q.1, q.2.1⟩⟩

theorem shrink3 (H : IsHull T c0 Y R g) (S : Sep c0 Y) {a1 l b : ℝ} (B : CliqueTiles c0 a1 l b) {C : Fin N} (deg : ∀ v, v ≠ C → 4 ≤ (T.nbr v).card)
    (d5 : ∀ v, T.edge C v → 5 ≤ (T.nbr v).card)
    {e : ℝ} (he : e = 1 ∨ e = -1) (ori : ∀ x u, T.edge x u → 0 < e * det3 (Y x) (Y u) (Y (T.turn x u))) {x u z : Fin N} (h : Bad3 T Y e C x u z)
    (two : T.turn (T.turn x u) u = z) : ∃ y, Bad3 T Y e C x y z ∧ size Y x y z < size Y x u z := by
  obtain ⟨h, hs⟩ := h
  have r := H.reg
  have s := S.1
  have t1 := r.corner h.xu
  generalize hy : T.turn x u = y at t1 two
  have t2 := r.corner (r.rev t1.uy)
  rw [two] at t2
  have yz : y ≠ z := fun q => h.no (q ▸ t1)
  have xz : x ≠ z := (r.ne h.zx).symm
  have xy : x ≠ y := r.ne (r.rev t1.yx)
  have ux : u ≠ x := (r.ne h.xu).symm
  have uz : u ≠ z := r.ne h.uz
  have at_u : ang (Y u) (Y x) (Y z) = crn T R g u x + crn T R g u y := by
    obtain ⟨m, hm, inj, A, _⟩ := H.chain s he ori h.xu (r.rev h.uz) xz h.d
    have o2 : orb T u x 2 = z := by rw [orb_succ, orb_one, hy, two]
    have : m = 1 := by
      rcases m with _ | _ | m
      · exact absurd (by rw [← hm, ← hy]; rfl) yz
      · rfl
      · have := inj (Set.mem_Iic.mpr (by omega : 2 ≤ m + 1 + 1 + 1)) (Set.mem_Iic.mpr le_rfl) (o2.trans hm.symm)
        omega
    subst this
    rw [A, sum_range_succ, sum_range_one, orb_zero, orb_one, hy]
  obtain ⟨w, hw⟩ := r.pre h.zx
  have at_z := (H.split s he ori t2.b hw ux (Ne.symm xy) h.rot.d).1
  have at_x := (H.split s he ori (r.corner h.zx).a t1.c uz.symm (fun q => h.rot.rot.no (q ▸ r.corner h.zx)) h.rot.rot.d).2.1
  have dn : 0 < e * det3 (Y x) (Y y) (Y z) := by have := at_z.1; rwa [Half.det3_rot] at this
  have at_y := H.other s he ori (r.rev t1.yx) t2.c t1.b xz dn.le
  refine ⟨y, ⟨⟨r.rev t1.yx, r.rev t2.yx, h.zx, fun t => ?_, dn.le⟩, fun q => ?_⟩, ?_⟩
  · have three : T.nbr y ⊆ {x, z, u} := fun j hj => r.cycle y (· ∈ ({x, z, u} : Finset (Fin N))) (fun i _ hi => by
      simp only [mem_insert, mem_singleton] at hi ⊢
      rcases hi with rfl | rfl | rfl
      · right; left; exact t.a.next
      · right; right; exact t2.c.next
      · left; exact t1.b.next) x (r.rev t1.yx) (by simp) j (r.rev (mem_nbr.mp hj))
    have c3 := (card_le_card three).trans card_le_three
    by_cases yC : y = C
    · subst yC; exact hs ⟨t1, t2.rot, t.rot.rot⟩
    · have := deg y yC; omega
  · obtain ⟨q1, q2, _⟩ := q
    have four : T.nbr y ⊆ {x, z, u, C} := fun j hj => r.cycle y (· ∈ ({x, z, u, C} : Finset (Fin N))) (fun i _ hi => by
      simp only [mem_insert, mem_singleton] at hi ⊢
      rcases hi with rfl | rfl | rfl | rfl
      · right; right; right; exact q1.a.next
      · right; right; left; exact t2.c.next
      · left; exact t1.b.next
      · right; left; exact q2.c.next) x (r.rev t1.yx) (by simp) j (r.rev (mem_nbr.mp hj))
    have := (card_le_card four).trans card_le_four
    have := d5 y (r.rev q1.uy)
    omega
  · have e1 := H.crn_ex S B t1
    have e2 := H.crn_ex S B t2
    unfold size
    rw [at_u, at_z.2, at_x.2]
    linarith

/-- **Every 3-cycle of edges is a tile or consists of the neighbours of `C`**, if all degrees except that of `C` are at least 4 and those of the neighbours of `C` at least 5. -/
theorem clique3 (H : IsHull T c0 Y R g) (S : Sep c0 Y) {C : Fin N} (deg : ∀ v, v ≠ C → 4 ≤ (T.nbr v).card) (d5 : ∀ v, T.edge C v → 5 ≤ (T.nbr v).card) {a1 l b : ℝ} (B : CliqueTiles c0 a1 l b)
    (n : CliqueNumW c0 a1 l b) (x u y : Fin N) (h1 : T.edge x u) (h2 : T.edge u y) (h3 : T.edge y x) : T.Tri x u y ∨ T.Tri y u x ∨ (T.edge C x ∧ T.edge C u ∧ T.edge C y) := by
  obtain ⟨e, he, ori⟩ := H.ori
  have r := H.reg
  have s := S.1
  -- no bad triangle
  have key : ∀ x u z, ¬ Bad3 T Y e C x u z := by
    by_contra q
    push Not at q
    obtain ⟨x0, u0, z0, h0⟩ := q
    obtain ⟨⟨x, u, z⟩, hp, least⟩ := (univ.filter fun p : Fin N × Fin N × Fin N => Bad3 T Y e C p.1 p.2.1 p.2.2).exists_min_image
      (fun p => size Y p.1 p.2.1 p.2.2) ⟨(x0, u0, z0), by simpa using h0⟩
    simp only [mem_filter, mem_univ, true_and, Prod.forall] at hp least
    -- the three corners
    have at_corner {x u z : Fin N} (h : Bad3 T Y e C x u z) (sz : ∀ a b c, Bad3 T Y e C a b c → size Y x u z ≤ size Y a b c) :
        a1 + (l * ((c0 - ⟪Y u, Y x⟫) / (1 - c0)) - b) + (l * ((c0 - ⟪Y u, Y z⟫) / (1 - c0)) - b) ≤ ang (Y u) (Y x) (Y z) ∧
        3 * a1 ≤ ang (Y u) (Y x) (Y z) ∧ ang (Y u) (Y x) (Y z) ≤ Real.pi ∧
        ⟪Y x, Y z⟫ - ⟪Y u, Y x⟫ * ⟪Y u, Y z⟫ = √((1 - ⟪Y u, Y x⟫ ^ 2) * (1 - ⟪Y u, Y z⟫ ^ 2)) * Real.cos (ang (Y u) (Y x) (Y z)) := by
      obtain ⟨w, hw⟩ := r.pre h.1.uz
      have xz : x ≠ z := (r.ne h.1.zx).symm
      have yz : T.turn x u ≠ z := fun q => h.1.no (q ▸ r.corner h.1.xu)
      have sp := (H.split s he ori ⟨h.1.xu, rfl⟩ hw xz yz h.1.d).2.2
      have ch := H.chain s he ori h.1.xu (r.rev h.1.uz) xz h.1.d
      rcases sp with ⟨two, _⟩ | ⟨v, hv, le⟩
      · obtain ⟨y, hy, lt⟩ := shrink3 H S B deg d5 he ori h two
        exact absurd (sz _ _ _ hy) (not_le.mpr lt)
      · have f1 := H.crn_first S B h.1.xu
        have f2 := H.crn_last S B hw
        have g1 := H.crn_lo S B h.1.xu
        have g2 := H.crn_lo S B hv
        have g3 := H.crn_lo S B hw.edge
        obtain ⟨m, hm, _, A, le'⟩ := ch
        have D := H.orb_dir s he ori h.1.xu (m + 1)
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
    exact numbersW n.ab n.a (lo (r.rev hp.1.xu)) (lo hp.1.uz) (lo (r.rev hp.1.zx)) (hi (r.rev hp.1.xu)) (hi hp.1.uz) (hi (r.rev hp.1.zx))
      c1.2.2.1 c2.2.2.1 c3.2.2.1 c1.2.2.2 c2' c3' c1.2.1 c2.2.1 c3.2.1 (fun p q => by linarith [sl p, sl q, c1.1])
      (fun p q => by linarith [sl p, sl q]) (fun p q => by linarith [sl p, sl q])
  by_cases t : T.Tri x u y
  · exact Or.inl t
  by_cases t' : T.Tri y u x
  · exact Or.inr (Or.inl t')
  right; right
  rcases le_total 0 (e * det3 (Y x) (Y u) (Y y)) with d | d
  · by_contra q
    exact key x u y ⟨⟨h1, h2, h3, t, d⟩, fun z => q ⟨z.1.yx, z.2.1.yx, z.2.2.yx⟩⟩
  · by_contra q
    exact key y u x ⟨⟨r.rev h2, r.rev h1, r.rev h3, t', by
      have : det3 (Y y) (Y u) (Y x) = -det3 (Y x) (Y u) (Y y) := by unfold det3; ring
      rw [this]; linarith⟩, fun z => q ⟨z.2.2.yx, z.2.1.yx, z.1.yx⟩⟩

end IsHull
end Tammes
