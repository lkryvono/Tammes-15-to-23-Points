import Tammes.DegCase

/-! # Degree 3 with a case distinction

`h` = number of the vertices of degree at least 6 that are neither the marked vertex `z` nor neighbours of it (label 3). With other weights for `h = 0`, `h = 1`, `h ≥ 2`
the inequality excludes a vertex of degree 3 also for 15 points (worker X1). A tile has at most `h` corners with the label 3. -/

namespace Tammes
open Finset Hull27 CertK
variable {N : ℕ} {T : Atlas N} {c0 : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ}

/-- the vertices with the label 3 -/
noncomputable def hi (T : Atlas N) (z : Fin N) : Finset (Fin N) := univ.filter fun v => lab T z v = 3

/-- is the label 3 -/
def th (i : ℕ) : ℕ := if i = 3 then 1 else 0

theorem corners_le (r : T.Regular) (z : Fin N) {x u y : Fin N} (t : T.Tri x u y) : th (lab T z x) + th (lab T z u) + th (lab T z y) ≤ (hi T z).card := by
  classical
  have xu := r.ne t.xu
  have uy := r.ne t.uy
  have yx := r.ne t.yx
  have e (v : Fin N) : th (lab T z v) = if v ∈ hi T z then 1 else 0 := by simp only [th, hi, mem_filter, mem_univ, true_and]
  have s : ∑ v ∈ ({x, u, y} : Finset (Fin N)), (if v ∈ hi T z then 1 else 0) ≤ (hi T z).card := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    exact card_le_card fun v hv => (mem_filter.mp hv).2
  rw [sum_insert (by simp [xu, yx.symm]), sum_insert (by simp [uy]), sum_singleton] at s
  rw [e, e, e]; omega

namespace TagData
variable {D : TagData}

theorem Ord.of_sorted_le (S : D.Sym) {c : ℕ} (h : ∀ i j k, 1 ≤ i → i ≤ j → j ≤ k → k ≤ 3 → ¬ k = 1 → th i + th j + th k ≤ c → D.Ord c0 i j k) {i j k : ℕ}
    (hi : 1 ≤ i ∧ i ≤ 3) (hj : 1 ≤ j ∧ j ≤ 3) (hk : 1 ≤ k ∧ k ≤ 3) (no : ¬ (i = 1 ∧ j = 1 ∧ k = 1)) (hc : th i + th j + th k ≤ c) : D.Ord c0 i j k := by
  rcases le_total i j with a1 | a1 <;> rcases le_total j k with a2 | a2 <;> rcases le_total i k with a3 | a3
  · exact h i j k hi.1 a1 a2 hk.2 (by omega) (by omega)
  · exact h i j k hi.1 a1 a2 hk.2 (by omega) (by omega)
  · exact ((h i k j hi.1 a3 a2 hj.2 (by omega) (by omega)).rot).swap S
  · exact (h k i j hk.1 a3 a1 hj.2 (by omega) (by omega)).rot
  · exact ((h j i k hj.1 a1 a3 hk.2 (by omega) (by omega)).rot.rot).swap S
  · exact (h j k i hj.1 a2 a3 hi.2 (by omega) (by omega)).rot.rot
  · exact (h k j i hk.1 a2 a1 hi.2 (by omega) (by omega)).swap S
  · exact (h k j i hk.1 a2 a1 hi.2 (by omega) (by omega)).swap S

/-- the inequalities between integers: a marked vertex of degree `k`, `h` vertices with the label 3 -/
def NumH (D : TagData) (N : ℕ) (lam mU mL mH : ℤ) (k h : ℕ) : Prop :=
  (∀ l < 4, D.w l ≤ 0) ∧ (∀ d < N, 3 ≤ d → mU * 10 ^ 6 ≤ D.st lam 1 d ∧ (d < 6 → mL * 10 ^ 6 ≤ D.st lam 2 d) ∧ (6 ≤ d → mH * 10 ^ 6 ≤ D.st lam 3 d)) ∧
    12 * lam * 10 ^ 6 < D.st lam 0 k + (k * mU + (N - 1 - k - h) * mL + h * mH) * 10 ^ 6
instance (N : ℕ) (lam mU mL mH : ℤ) (k h : ℕ) : Decidable (D.NumH N lam mU mL mH k h) := by unfold NumH; infer_instance

theorem no_markH (H : IsHull T c0 Y R g) (s : Sep c0 Y) (h1 : c0 < 1) (z : Fin N) (S : D.Sym) (hub : D.Hub c0)
    (ord : ∀ x u y, T.Tri x u y → x ≠ z → u ≠ z → y ≠ z → D.Ord c0 (lab T z x) (lab T z u) (lab T z y))
    (rim : ∀ x u y, T.Tri x u y → x ≠ z → u ≠ z → y ≠ z → T.edge z x → T.edge z u → (D.b = 0 ∧ D.B = 0) ∨ T.turn u x = z)
    {lam mU mL mH : ℤ} (num : D.NumH N lam mU mL mH (T.nbr z).card (hi T z).card) : False := by
  classical
  obtain ⟨w0, low, tot⟩ := num
  have a := sum_le H s h1 z S hub ord rim
  have dg := H.darts
  have r := H.sphere.toRegular
  have nz : z ∉ T.nbr z := fun h => r.ne (Hull27.Atlas.mem_nbr.mp h) rfl
  have cN (v : Fin N) : (T.nbr v).card < N := by
    have : T.nbr v ⊂ univ := ⟨subset_univ _, fun h => r.ne (Hull27.Atlas.mem_nbr.mp (h (mem_univ v))) rfl⟩
    simpa using card_lt_card this
  let G : Fin N → ℝ := fun v => (mL : ℝ) / 2 ^ 16 + (if v = z then (D.st lam 0 (T.nbr z).card : ℝ) / 10 ^ 6 / 2 ^ 16 - (mL : ℝ) / 2 ^ 16 else 0)
    + (if v ∈ T.nbr z then (mU : ℝ) / 2 ^ 16 - (mL : ℝ) / 2 ^ 16 else 0) + if v ∈ hi T z then (mH : ℝ) / 2 ^ 16 - (mL : ℝ) / 2 ^ 16 else 0
  have le : ∀ v, G v ≤ 2 * Real.pi * (D.w (lab T z v) : ℝ) - (T.nbr v).card * ((D.p (lab T z v) : ℝ) / 2 ^ 16) + (lam : ℝ) / 2 ^ 16 * (6 - (T.nbr v).card) := by
    intro v
    have l := low _ (cN v) (r.degree v)
    have cs (n : ℤ) : ((n * 10 ^ 6 : ℤ) : ℝ) / 10 ^ 6 / 2 ^ 16 = (n : ℝ) / 2 ^ 16 := by push_cast; ring
    have mem : v ∈ hi T z ↔ lab T z v = 3 := by simp only [hi, mem_filter, mem_univ, true_and]
    by_cases hv : v = z
    · subst hv
      have := st_le (D := D) (lam := lam) (k := (T.nbr v).card) (w0 0 (by norm_num)) le_rfl
      have n3 : v ∉ hi T v := by rw [mem, lab_z]; norm_num
      simp only [G, nz, n3, if_true, if_false, lab_z]
      linarith
    by_cases hn : v ∈ T.nbr z
    · have := st_le (D := D) (w0 1 (by norm_num)) l.1
      have l1 := lab_nbr r (Hull27.Atlas.mem_nbr.mp hn)
      have n3 : v ∉ hi T z := by rw [mem, l1]; norm_num
      rw [cs] at this
      simp only [G, hv, hn, n3, if_true, if_false, l1]
      linarith
    · have ne : ¬ T.edge z v := fun h => hn (Hull27.Atlas.mem_nbr.mpr h)
      by_cases h6 : (T.nbr v).card < 6
      · have := st_le (D := D) (w0 2 (by norm_num)) (l.2.1 h6)
        have l2 : lab T z v = 2 := by simp only [lab, hv, ne, h6, if_true, if_false]
        have n3 : v ∉ hi T z := by rw [mem, l2]; norm_num
        rw [cs] at this
        simp only [G, hv, hn, n3, if_false, l2]
        linarith
      · have := st_le (D := D) (w0 3 (by norm_num)) (l.2.2 (not_lt.mp h6))
        have l3 : lab T z v = 3 := by simp only [lab, hv, ne, h6, if_false]
        have n3 : v ∈ hi T z := mem.mpr l3
        rw [cs] at this
        simp only [G, hv, hn, n3, if_false, if_true, l3]
        linarith
  have b := sum_le_sum fun v (_ : v ∈ univ) => le v
  have b' : ∑ v, (lam : ℝ) / 2 ^ 16 * (6 - ((T.nbr v).card : ℝ)) = 12 * ((lam : ℝ) / 2 ^ 16) := by
    rw [← mul_sum, sum_sub_distrib, dg]; simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  simp only [sum_add_distrib, b'] at b
  simp only [G, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_ite_eq', mem_univ, if_true, sum_ite_mem, univ_inter] at b
  have t : (12 : ℝ) * lam * 10 ^ 6 < D.st lam 0 (T.nbr z).card + ((T.nbr z).card * mU + (N - 1 - (T.nbr z).card - (hi T z).card) * mL + (hi T z).card * mH) * 10 ^ 6 := by
    exact_mod_cast tot
  have t' := div_lt_div_of_pos_right (div_lt_div_of_pos_right t (by norm_num : (0 : ℝ) < 10 ^ 6)) (by norm_num : (0 : ℝ) < 2 ^ 16)
  have e1 : (12 : ℝ) * lam * 10 ^ 6 / 10 ^ 6 / 2 ^ 16 = 12 * (lam / 2 ^ 16) := by ring
  have e2 : ((D.st lam 0 (T.nbr z).card : ℝ) + ((T.nbr z).card * mU + (N - 1 - (T.nbr z).card - (hi T z).card) * mL + (hi T z).card * mH) * 10 ^ 6) / 10 ^ 6 / 2 ^ 16
      = (D.st lam 0 (T.nbr z).card : ℝ) / 10 ^ 6 / 2 ^ 16 + (T.nbr z).card * (mU / 2 ^ 16) + (N - 1 - (T.nbr z).card - (hi T z).card) * (mL / 2 ^ 16)
        + (hi T z).card * (mH / 2 ^ 16) := by ring
  rw [e1, e2] at t'
  linarith

/-- the rows with at most `c` corners of the label 3 -/
def rows0 (D : TagData) : List Row := [D.hubRow, D.ordRow 1 1 2, D.ordRow 1 2 2, D.ordRow 2 2 2]
def rowsOne (D : TagData) : List Row := D.rows0 ++ [D.ordRow 1 1 3, D.ordRow 1 2 3, D.ordRow 2 2 3]
theorem hub_of0 (h : ∀ r ∈ D.rows0, Holds c0 r) : D.Hub c0 := by
  have := h D.hubRow (by simp only [rows0, List.mem_cons, true_or])
  exact this
theorem ords_of0 (h : ∀ r ∈ D.rows0, Holds c0 r) : ∀ i j k, 1 ≤ i → i ≤ j → j ≤ k → k ≤ 3 → ¬ k = 1 → th i + th j + th k ≤ 0 → D.Ord c0 i j k := by
  intro i j k h1 h2 h3 h4 h5 h6
  have k2 : k ≠ 3 := fun e => by subst e; simp [th] at h6
  have m : D.ordRow i j k ∈ D.rows0 := by
    have : k ≤ 2 := by omega
    have : i ≤ 2 := by omega
    have : j ≤ 2 := by omega
    interval_cases i <;> interval_cases j <;> interval_cases k <;> first | (exfalso; omega) | simp only [rows0, List.mem_cons, true_or, or_true]
  have := h _ m
  exact this
theorem ords_of1 (h : ∀ r ∈ D.rowsOne, Holds c0 r) : ∀ i j k, 1 ≤ i → i ≤ j → j ≤ k → k ≤ 3 → ¬ k = 1 → th i + th j + th k ≤ 1 → D.Ord c0 i j k := by
  intro i j k h1 h2 h3 h4 h5 h6
  have j2 : j ≠ 3 := fun e => by
    have : k = 3 := by omega
    subst e this; simp [th] at h6
  have m : D.ordRow i j k ∈ D.rowsOne := by
    have : i ≤ 2 := by omega
    have : j ≤ 2 := by omega
    interval_cases i <;> interval_cases j <;> interval_cases k <;>
      first | (exfalso; omega) | simp only [rowsOne, rows0, List.mem_append, List.mem_cons, true_or, or_true]
  have := h _ m
  exact this
end TagData

/-- **No vertex of degree 3**, with three different weights. -/
theorem four_le_of_split (D0 D1 D2 : TagData) (S0 : D0.Sym) (S1 : D1.Sym) (S2 : D2.Sym) (h1 : c0 < 1) (r0 : ∀ r ∈ D0.rows0, Holds c0 r) (r1 : ∀ r ∈ D1.rowsOne, Holds c0 r)
    (r2 : ∀ r ∈ D2.rows, Holds c0 r) (hN : 5 ≤ N) {l0 u0 a0 b0 l1 u1 a1 b1 l2 u2 a2 b2 : ℤ} (n0 : D0.NumH N l0 u0 a0 b0 3 0) (n1 : D1.NumH N l1 u1 a1 b1 3 1)
    (n2 : ∀ h ≤ N, 2 ≤ h → D2.NumH N l2 u2 a2 b2 3 h) (H : IsHull T c0 Y R g) (s : Sep c0 Y) (v : Fin N) : 4 ≤ (T.nbr v).card := by
  by_contra h
  have r := H.sphere.toRegular
  have h3 : (T.nbr v).card = 3 := by have := r.degree v; omega
  have rim : ∀ x u y, T.Tri x u y → x ≠ v → u ≠ v → y ≠ v → T.edge v x → T.edge v u → T.turn u x = v := fun x u y t _ _ hy a b =>
    (r.rim_three h3 a b t.xu).resolve_left fun h => hy (t.a.next.symm.trans h)
  have no : ∀ x u y, T.Tri x u y → x ≠ v → u ≠ v → y ≠ v → ¬ (lab T v x = 1 ∧ lab T v u = 1 ∧ lab T v y = 1) := by
    rintro x u y t hx hu hy ⟨a, b, c⟩
    exact H.one_rim hN h3 t ⟨rim x u y t hx hu hy (lab_one a) (lab_one b), rim u y x t.rot hu hy hx (lab_one b) (lab_one c)⟩
  have hc : (hi T v).card ≤ N := by simpa using card_le_univ (hi T v)
  rcases Nat.lt_trichotomy (hi T v).card 1 with c | c | c
  · have c : (hi T v).card = 0 := by omega
    exact TagData.no_markH H s h1 v S0 (TagData.hub_of0 r0) (fun x u y t hx hu hy => TagData.Ord.of_sorted_le S0 (TagData.ords_of0 r0) (lab_range hx) (lab_range hu)
      (lab_range hy) (no x u y t hx hu hy) (c ▸ corners_le r v t)) (fun x u y t hx hu hy a b => Or.inr (rim x u y t hx hu hy a b)) (by rw [h3, c]; exact n0)
  · exact TagData.no_markH H s h1 v S1 (TagData.hub_of0 fun r hr => r1 r (List.mem_append_left _ hr)) (fun x u y t hx hu hy =>
      TagData.Ord.of_sorted_le S1 (TagData.ords_of1 r1) (lab_range hx) (lab_range hu) (lab_range hy) (no x u y t hx hu hy) (c ▸ corners_le r v t))
      (fun x u y t hx hu hy a b => Or.inr (rim x u y t hx hu hy a b)) (by rw [h3, c]; exact n1)
  · exact TagData.no_markH H s h1 v S2 (TagData.hub_of r2) (fun x u y t hx hu hy =>
      TagData.Ord.of_sorted S2 (TagData.ords_of r2) (lab_range hx) (lab_range hu) (lab_range hy) (no x u y t hx hu hy))
      (fun x u y t hx hu hy a b => Or.inr (rim x u y t hx hu hy a b)) (by rw [h3]; exact n2 _ hc c)

end Tammes
