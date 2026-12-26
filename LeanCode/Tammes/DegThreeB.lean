import Tammes.DegThree

/-! # The degrees 3 and 8 do not occur together (worker E) -/

namespace Tammes
open Finset Hull27 CertK
open scoped RealInnerProductSpace
variable {N : ℕ} {T : Atlas N} {c0 : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ}

/-- 0 the vertex `C` of degree 3, 1 the vertex `P` of degree `k`, 2 the neighbours of `C`, 3 the rest -/
def okoFar (i j k : ℕ) : Bool := !((i == 1 && j == 1) || (j == 1 && k == 1) || (k == 1 && i == 1)) && !(i == 2 && j == 2 && k == 2)

/-- not adjacent -/
theorem no_three_far (D : Hub) (S : D.Sym) (nc : ∀ i, D.nc i = (i == 2)) {p : ℕ → ℤ} {B : ℕ → ℕ → ℤ} (Bs : ∀ i j, B i j = B j i) (h1 : c0 < 1) (hN : 5 ≤ N) {k K : ℕ}
    (rows : ∀ w ∈ D.list p B (fun _ _ => 0) [1, 2, 3] (fun i j => i == 2 && j == 2) okoFar, Holds c0 w) {lam m : ℤ}
    (num : (∀ i < 4, D.w i ≤ 0) ∧ (∀ d ≤ K, 3 ≤ d → m ≤ D.st p lam 2 d ∧ m ≤ D.st p lam 3 d) ∧ 12 * lam * 10 ^ 6 < D.st p lam 0 3 + D.st p lam 1 k + (N - 2) * m)
    (H : IsHull T c0 Y R g) (s : Sep c0 Y) (deg : ∀ v, (T.nbr v).card ≤ K) {C P : Fin N} (h3 : (T.nbr C).card = 3) (hk : (T.nbr P).card = k) (PC : P ≠ C)
    (e : ¬ T.edge C P) : False := by
  classical
  have r := H.sphere.toRegular
  let l : Fin N → ℕ := fun v => if v = C then 0 else if v = P then 1 else if T.edge C v then 2 else 3
  have lC : l C = 0 := by simp only [l, if_true]
  have lP : l P = 1 := by simp only [l, PC, if_true, if_false]
  have l2 {v} (h : T.edge C v) : l v = 2 := by
    have n : v ≠ P := fun n => e (n ▸ h)
    simp only [l, (r.ne h).symm, n, h, if_true, if_false]
  have l1 {v} (h : l v = 1) : v = P := by simp only [l] at h; split_ifs at h with a b <;> first | exact b | simp at h
  have F : D.Fit T C l := Hub.fit_three r h3 fun v => by
    rw [nc]
    refine ⟨fun h => ?_, fun h => by rw [l2 h]; rfl⟩
    simp only [l] at h
    split_ifs at h with a b c <;> first | exact c | simp at h
  have a := Hub.corners_list r H.toMetric s h1 S F Bs (fun _ => 0) lC (L := [1, 2, 3]) (e := fun _ _ => 0) (okh := fun i j => i == 2 && j == 2) (oko := okoFar)
    (fun v hv => by simp only [l, hv, if_false, List.mem_cons, List.not_mem_nil, or_false]; split_ifs <;> omega)
    (fun u y t => ⟨by rw [l2 t.xu, l2 (r.rev t.yx)]; rfl, rfl⟩)
    (fun x u y t hx hu hy => by
      have n3 : ¬ (l x = 2 ∧ l u = 2 ∧ l y = 2) := fun h => H.three_link hN h3 t
        ⟨(F.nbr x).mp (by rw [nc, h.1]; rfl), (F.nbr u).mp (by rw [nc, h.2.1]; rfl), (F.nbr y).mp (by rw [nc, h.2.2]; rfl)⟩
      have a1 : ¬ (l x = 1 ∧ l u = 1) := fun h => r.ne t.xu ((l1 h.1).trans (l1 h.2).symm)
      have a2 : ¬ (l u = 1 ∧ l y = 1) := fun h => r.ne t.uy ((l1 h.1).trans (l1 h.2).symm)
      have a3 : ¬ (l y = 1 ∧ l x = 1) := fun h => r.ne t.yx ((l1 h.1).trans (l1 h.2).symm)
      unfold okoFar
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
      tauto)
    rows
  obtain ⟨w0, low, lt⟩ := num
  have b := H.fin_sum (w := fun v => D.w (l v)) (p := fun v => p (l v)) (m := fun v => m + ((if v = C then D.st p lam 0 3 - m else 0) + if v = P then D.st p lam 1 k - m else 0))
    (fun v => w0 _ (by simp only [l]; split_ifs <;> omega)) a lam fun v => by
      show _ ≤ D.st p lam (l v) (T.nbr v).card
      by_cases c : v = C
      · subst c; rw [lC, h3, if_pos rfl, if_neg PC.symm]; linarith
      by_cases d : v = P
      · subst d; rw [lP, hk, if_pos rfl, if_neg PC]; linarith
      · rw [if_neg c, if_neg d]
        have q := low _ (deg v) (r.degree v)
        simp only [l, c, d, if_false]
        split_ifs
        · linarith [q.1]
        · linarith [q.2]
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_ite_eq', mem_univ, if_true, mul_zero, zero_add] at b
  linarith

/-- 0 the vertex `C` of degree 3, 1 the vertex `P` of degree `k`, 2 the other neighbours of `C`, 3 the other neighbours of `P`, 4 the rest of degree at most 5, 5 the rest of degree
at least 6 -/
def okhNear (i j : ℕ) : Bool := (i == 1 && j == 2) || (i == 2 && j == 1) || (i == 2 && j == 2)
def okoNear (i j k : ℕ) : Bool := !((i == 1 && j == 1) || (j == 1 && k == 1) || (k == 1 && i == 1)) && !((i == 2 || i == 1) && (j == 2 || j == 1) && (k == 2 || k == 1)) &&
  !((i == 1 || j == 1 || k == 1) && (Nat.ble 4 i || Nat.ble 4 j || Nat.ble 4 k))

theorem okoNear_of {i j k : ℕ} (n3 : ¬ ((i = 2 ∨ i = 1) ∧ (j = 2 ∨ j = 1) ∧ (k = 2 ∨ k = 1))) (a1 : ¬ (i = 1 ∧ j = 1)) (a2 : ¬ (j = 1 ∧ k = 1)) (a3 : ¬ (k = 1 ∧ i = 1))
    (b1 : i = 1 → i < 4 ∧ j < 4 ∧ k < 4) (b2 : j = 1 → j < 4 ∧ k < 4 ∧ i < 4) (b3 : k = 1 → k < 4 ∧ i < 4 ∧ j < 4) : okoNear i j k = true := by
  have b4 : (i = 1 ∨ j = 1 ∨ k = 1) → i < 4 ∧ j < 4 ∧ k < 4 := by tauto
  clear b1 b2 b3
  unfold okoNear
  have q (n : ℕ) : Nat.ble 4 n = false ↔ n < 4 := by rw [← not_iff_not, Bool.not_eq_false, Nat.ble_eq]; omega
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq, q]
  tauto

/-- adjacent -/
theorem no_three_near (D : Hub) (S : D.Sym) (nc : ∀ i, D.nc i = (i == 1 || i == 2)) {p : ℕ → ℤ} {B : ℕ → ℕ → ℤ} (Bs : ∀ i j, B i j = B j i) (h1 : c0 < 1) (hN : 5 ≤ N) {k K : ℕ}
    {del : ℤ} (rows : ∀ w ∈ D.list p B (fun i j => if i == 1 || j == 1 then del else 0) [1, 2, 3, 4, 5] okhNear okoNear, Holds c0 w) {lam m mW : ℤ}
    (num : (∀ i < 6, D.w i ≤ 0) ∧ (∀ d ≤ K, 3 ≤ d → mW ≤ D.st p lam 2 d ∧ mW ≤ D.st p lam 3 d ∧ (d < 6 → m ≤ D.st p lam 4 d) ∧ (6 ≤ d → m ≤ D.st p lam 5 d)) ∧
      (2 * del + 12 * lam) * 10 ^ 6 < D.st p lam 0 3 + D.st p lam 1 k + (k - 1) * mW + (N - 1 - k) * m)
    (H : IsHull T c0 Y R g) (s : Sep c0 Y) (deg : ∀ v, (T.nbr v).card ≤ K) {C P : Fin N} (h3 : (T.nbr C).card = 3) (hk : (T.nbr P).card = k)
    (e : T.edge C P) : False := by
  classical
  have r := H.sphere.toRegular
  have PC : P ≠ C := (r.ne e).symm
  let l : Fin N → ℕ := fun v => if v = C then 0 else if v = P then 1 else if T.edge C v then 2 else if T.edge P v then 3 else if (T.nbr v).card < 6 then 4 else 5
  have lC : l C = 0 := by simp only [l, if_true]
  have lP : l P = 1 := by simp only [l, PC, if_true, if_false]
  have l2 {v} (h : T.edge C v) (n : v ≠ P) : l v = 2 := by simp only [l, (r.ne h).symm, n, h, if_true, if_false]
  have l1 {v} (h : l v = 1) : v = P := by simp only [l] at h; split_ifs at h with a b <;> first | exact b | simp at h
  have F : D.Fit T C l := Hub.fit_three r h3 fun v => by
    rw [nc]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simp only [l] at h
      split_ifs at h with a b c <;> first | exact c | (subst b; exact e) | simp at h
    · by_cases b : v = P
      · rw [b, lP]; rfl
      · rw [l2 h b]; rfl
  have big {v} (h : T.edge P v) (c : v ≠ C) : l v < 4 := by simp only [l, c, h, if_true, if_false]; split_ifs <;> omega
  have t1 := r.corner e
  have t2 := r.corner (r.rev e)
  obtain ⟨nC, ab⟩ := r.nbr_three h3 e
  have a := Hub.corners_list r H.toMetric s h1 S F Bs (fun u => if u = P ∨ u = T.turn P C then del else 0) lC (L := [1, 2, 3, 4, 5])
    (e := fun i j => if i == 1 || j == 1 then del else 0) (okh := okhNear) (oko := okoNear)
    (fun v hv => by simp only [l, hv, if_false, List.mem_cons, List.not_mem_nil, or_false]; split_ifs <;> omega)
    (fun u y t => by
      have eu := t.xu
      have ey := r.rev t.yx
      by_cases hu : u = P
      · have hy : y ≠ P := fun h => r.ne t.uy (hu.trans h.symm)
        rw [hu, lP, l2 ey hy, if_pos (Or.inl rfl)]; exact ⟨rfl, rfl⟩
      · by_cases hy : y = P
        · have q : u = T.turn P C := by rw [← hy]; exact t.c.next.symm
          rw [if_pos (Or.inr q), hy, lP, l2 eu hu]; exact ⟨rfl, rfl⟩
        · have q : u ≠ T.turn P C := fun q => hy (r.inj (x := y) (y := P) (r.rev ey) (r.rev e) (t.c.next.trans q))
          rw [if_neg (not_or.mpr ⟨hu, q⟩), l2 eu hu, l2 ey hy]; exact ⟨rfl, rfl⟩)
    (fun x u y t hx hu hy => by
      have n3 : ¬ ((l x = 2 ∨ l x = 1) ∧ (l u = 2 ∨ l u = 1) ∧ (l y = 2 ∨ l y = 1)) := fun h => H.three_link hN h3 t
        ⟨(F.nbr x).mp (by rw [nc]; rcases h.1 with h | h <;> rw [h] <;> rfl), (F.nbr u).mp (by rw [nc]; rcases h.2.1 with h | h <;> rw [h] <;> rfl),
          (F.nbr y).mp (by rw [nc]; rcases h.2.2 with h | h <;> rw [h] <;> rfl)⟩
      have a1 : ¬ (l x = 1 ∧ l u = 1) := fun h => r.ne t.xu ((l1 h.1).trans (l1 h.2).symm)
      have a2 : ¬ (l u = 1 ∧ l y = 1) := fun h => r.ne t.uy ((l1 h.1).trans (l1 h.2).symm)
      have a3 : ¬ (l y = 1 ∧ l x = 1) := fun h => r.ne t.yx ((l1 h.1).trans (l1 h.2).symm)
      have p1 : ∀ {x u y}, T.Tri x u y → u ≠ C → y ≠ C → l x = 1 → l x < 4 ∧ l u < 4 ∧ l y < 4 := fun {x u y} t hu hy h => by
        obtain rfl := l1 h
        exact ⟨by rw [h]; norm_num, big t.xu hu, big (r.rev t.yx) hy⟩
      exact okoNear_of n3 a1 a2 a3 (p1 t hu hy) (p1 t.rot hy hx) (p1 t.rot.rot hx hu))
    rows
  have sumE : ∑ u ∈ T.nbr C, (if u = P ∨ u = T.turn P C then del else 0) = 2 * del := by
    have nP : T.turn P C ≠ P := (r.turn_ne (r.rev e)).1
    have mP : P ∈ T.nbr C := Hull27.Atlas.mem_nbr.mpr e
    have mQ : T.turn P C ∈ T.nbr C := Hull27.Atlas.mem_nbr.mpr t2.uy
    have : ∀ u, (if u = P ∨ u = T.turn P C then del else 0) = (if u = P then del else 0) + if u = T.turn P C then del else 0 := fun u => by
      by_cases a : u = P
      · have : u ≠ T.turn P C := fun b => nP (b.symm.trans a)
        simp only [a, true_or, if_true, nP.symm, if_false, add_zero]
      · simp only [a, false_or, if_false, zero_add]
    simp only [this, sum_add_distrib, sum_ite_eq', mP, mQ, if_true]; ring
  rw [sumE] at a
  obtain ⟨w0, low, lt⟩ := num
  have b := H.fin_sum (w := fun v => D.w (l v)) (p := fun v => p (l v)) (m := fun v => m + ((if T.edge P v then mW - m else 0) + ((if v = C then D.st p lam 0 3 - mW else 0) +
      if v = P then D.st p lam 1 k - m else 0)))
    (fun v => w0 _ (by simp only [l]; split_ifs <;> omega)) a lam fun v => by
      show _ ≤ D.st p lam (l v) (T.nbr v).card
      by_cases c : v = C
      · subst c; rw [lC, h3, if_pos rfl, if_neg PC.symm, if_pos (r.rev e)]; linarith
      by_cases d : v = P
      · subst d; rw [lP, hk, if_pos rfl, if_neg PC, if_neg fun h => r.ne h rfl]; linarith
      · rw [if_neg c, if_neg d]
        have q := low _ (deg v) (r.degree v)
        by_cases x : T.edge P v
        · simp only [l, c, d, x, if_false, if_true]
          split_ifs
          · linarith [q.1]
          · linarith [q.2.1]
        · have y : ¬ T.edge C v := fun y => x (r.link_adj h3 e y (Ne.symm d))
          simp only [l, c, d, x, y, if_false]
          split_ifs with z
          · linarith [q.2.2.1 z]
          · linarith [q.2.2.2 (not_lt.mp z)]
  have cnt : ∑ v, (if T.edge P v then mW - m else 0) = k * (mW - m) := by
    rw [← sum_filter]
    have : (univ.filter fun v => T.edge P v) = T.nbr P := by ext v; simp [Hull27.Atlas.mem_nbr]
    rw [this, sum_const, hk, nsmul_eq_mul]
  simp only [sum_add_distrib, cnt, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_ite_eq', mem_univ, if_true] at b
  linarith

end Tammes
