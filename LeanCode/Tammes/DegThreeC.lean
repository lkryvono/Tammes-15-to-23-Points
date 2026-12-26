import Tammes.DegThree

/-! # At most one vertex of degree 3 (worker E) -/

namespace Tammes
open Finset Hull27 CertK
open scoped RealInnerProductSpace
variable {N : ℕ} {T : Atlas N} {c0 : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ}

/-- Labels: 0 the two vertices `C, D` of degree 3; 3 neighbours of `C` only, 4 of `D` only, 5 of both; 1 the rest of degree at most 5, 2 the rest of degree at least 6. -/
def isC (i : ℕ) : Bool := i == 3 || i == 5
def isD (i : ℕ) : Bool := i == 4 || i == 5

/-- weights; edges: `n` ordinary, `n1` opposite one of the two vertices, `n2` opposite both; the transfer `b x + B` -/
structure Twin where
  w : ℕ → ℤ
  p : ℕ → ℤ
  (n n1 n2 b B : ℤ)
namespace Twin
variable (D : Twin)
def nn (i j : ℕ) : ℤ := if i = 0 ∨ j = 0 then 0 else if (isC i && isC j) = true then (if (isD i && isD j) = true then D.n2 else D.n1) else if (isD i && isD j) = true then D.n1 else D.n
/-- the side between the labels `i, j` with transfer factor `e` -/
def sd (e : ℤ) (i j : ℕ) : ℤ × ℤ × ℤ × ℤ := (D.w i + D.w j, D.nn i j, 0, e * D.b)
def out (i j : ℕ) : ℤ := (if (isC i && isC j) = true then -1 else 0) + if (isD i && isD j) = true then -1 else 0
def okO (i j k : ℕ) : Bool := !(isC i && isC j && isC k) && !(isD i && isD j && isD k) && !(i == 5 && j == 5) && !(j == 5 && k == 5) && !(k == 5 && i == 5)
def hubs (f h : ℕ → Bool) : List Row := [3, 4, 5].flatMap fun i => [3, 4, 5].filterMap fun j => if (f i && f j) = true then
  some (D.sd 0 0 i, D.sd (1 + if (h i && h j) = true then -1 else 0) i j, D.sd 0 j 0, D.p 0 + D.p i + D.p j - (1 + if (h i && h j) = true then -1 else 0) * D.B) else none
def ords : List Row := [1, 2, 3, 4, 5].flatMap fun i => [1, 2, 3, 4, 5].flatMap fun j => [1, 2, 3, 4, 5].filterMap fun k => if okO i j k = true then
  some (D.sd (out i j) i j, D.sd (out j k) j k, D.sd (out k i) k i, D.p i + D.p j + D.p k - (out i j + out j k + out k i) * D.B) else none
def rows : List Row := D.hubs isC isD ++ (D.hubs isD isC ++ D.ords)

variable {D}
theorem mem_hubs {f h : ℕ → Bool} {i j : ℕ} (hi : i ∈ [3, 4, 5]) (hj : j ∈ [3, 4, 5]) (k : (f i && f j) = true) :
    ((D.sd 0 0 i, D.sd (1 + if (h i && h j) = true then -1 else 0) i j, D.sd 0 j 0, D.p 0 + D.p i + D.p j - (1 + if (h i && h j) = true then -1 else 0) * D.B) : Row) ∈ D.hubs f h := by
  unfold hubs
  exact List.mem_flatMap.mpr ⟨i, hi, List.mem_filterMap.mpr ⟨j, hj, if_pos k⟩⟩
theorem mem_ords {i j k : ℕ} (hi : i ∈ [1, 2, 3, 4, 5]) (hj : j ∈ [1, 2, 3, 4, 5]) (hk : k ∈ [1, 2, 3, 4, 5]) (h : okO i j k = true) :
    ((D.sd (out i j) i j, D.sd (out j k) j k, D.sd (out k i) k i, D.p i + D.p j + D.p k - (out i j + out j k + out k i) * D.B) : Row) ∈ D.ords := by
  unfold ords
  exact List.mem_flatMap.mpr ⟨i, hi, List.mem_flatMap.mpr ⟨j, hj, List.mem_filterMap.mpr ⟨k, hk, if_pos h⟩⟩⟩

theorem okO_of {i j k : ℕ} (k1 : ¬ (isC i = true ∧ isC j = true ∧ isC k = true)) (k2 : ¬ (isD i = true ∧ isD j = true ∧ isD k = true)) (k3 : ¬ (i = 5 ∧ j = 5))
    (k4 : ¬ (j = 5 ∧ k = 5)) (k5 : ¬ (k = 5 ∧ i = 5)) : okO i j k = true := by
  unfold okO
  simp only [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, beq_iff_eq]
  exact ⟨⟨⟨⟨fun h => k1 ⟨h.1.1, h.1.2, h.2⟩, fun h => k2 ⟨h.1.1, h.1.2, h.2⟩⟩, k3⟩, k4⟩, k5⟩

variable (D)
theorem nn_comm (i j : ℕ) : D.nn i j = D.nn j i := by unfold nn; simp only [or_comm, Bool.and_comm]
end Twin

/-- the star of a vertex with the label `i` and the degree `d`, in units of `2⁻¹⁶ 10⁻⁶` -/
def Twin.st (D : Twin) (lam : ℤ) (i d : ℕ) : ℤ := D.w i * piHi + (-(d * D.p i) + lam * (6 - d)) * 10 ^ 6
/-- the inequalities between integers; `mC`, `mU`, `m`: bounds for the two vertices, their neighbours, the rest -/
def Twin.Num (D : Twin) (N : ℕ) (lam mC mU m : ℤ) (K : ℕ) : Prop :=
  (0 ≤ D.n ∧ 0 ≤ D.n1 ∧ 0 ≤ D.n2) ∧ (∀ i < 6, D.w i ≤ 0) ∧ mC ≤ D.st lam 0 3 ∧ (∀ d ≤ K, 3 ≤ d → (d < 6 → m ≤ D.st lam 1 d) ∧ (6 ≤ d → m ≤ D.st lam 2 d) ∧
    mU ≤ D.st lam 3 d ∧ mU ≤ D.st lam 4 d ∧ mU ≤ D.st lam 5 d) ∧ mU ≤ m ∧ 12 * lam * 10 ^ 6 < 2 * mC + 6 * mU + (N - 8) * m
instance (D : Twin) (N : ℕ) (lam mC mU m : ℤ) (K : ℕ) : Decidable (D.Num N lam mC mU m K) := by unfold Twin.Num; infer_instance

/-- **Two vertices of degree 3 do not occur.** -/
theorem one_three (D : Twin) (h1 : c0 < 1) (hN : 5 ≤ N) (rows : ∀ w ∈ D.rows, Holds c0 w) {K : ℕ} {lam mC mU m : ℤ}
    (num : D.Num N lam mC mU m K)
    (H : IsHull T c0 Y R g) (s : Sep c0 Y) (deg : ∀ v, (T.nbr v).card ≤ K) {C C' : Fin N} (h3 : (T.nbr C).card = 3) (h3' : (T.nbr C').card = 3) : C = C' := by
  classical
  by_contra ne
  have r := H.sphere.toRegular
  have na := H.three_three hN h3 h3'
  have na' := H.three_three hN h3' h3
  obtain ⟨l, hl⟩ : ∃ l : Fin N → ℕ, l = fun v => if v = C ∨ v = C' then 0 else if T.edge C v then (if T.edge C' v then 5 else 3) else if T.edge C' v then 4 else
    if (T.nbr v).card < 6 then 1 else 2 := ⟨_, rfl⟩
  have lC : l C = 0 := by rw [hl]; simp only [true_or, if_true]
  have lC' : l C' = 0 := by rw [hl]; simp only [or_true, if_true]
  have nz {v} (a : v ≠ C) (b : v ≠ C') : l v ∈ [1, 2, 3, 4, 5] := by
    rw [hl]; simp only [a, b, or_self, if_false, List.mem_cons, List.not_mem_nil, or_false]; split_ifs <;> omega
  have fC v : isC (l v) = true ↔ T.edge C v := by
    by_cases a : v = C
    · rw [a, lC]; exact ⟨fun h => by simp [isC] at h, fun h => absurd rfl (r.ne h)⟩
    by_cases b : v = C'
    · rw [b, lC']; exact ⟨fun h => by simp [isC] at h, fun h => absurd h na⟩
    rw [hl]; simp only [a, b, or_self, if_false]
    split_ifs with x y z u <;> simp [isC, x]
  have fD v : isD (l v) = true ↔ T.edge C' v := by
    by_cases a : v = C
    · rw [a, lC]; exact ⟨fun h => by simp [isD] at h, fun h => absurd h na'⟩
    by_cases b : v = C'
    · rw [b, lC']; exact ⟨fun h => by simp [isD] at h, fun h => absurd rfl (r.ne h)⟩
    rw [hl]; simp only [a, b, or_self, if_false]
    split_ifs with x y z u <;> simp_all [isD]
  -- transfers at the two stars
  let mk (f : ℕ → Bool) : Hub := ⟨0, 0, 0, 0, f⟩
  have F : (mk isC).Fit T C l := Hub.fit_three r h3 fC
  have F' : (mk isD).Fit T C' l := Hub.fit_three r h3' fD
  let o : Fin N → Fin N → ℤ := fun x u => opp T C x u + opp T C' x u
  have oneg : ∀ x u, o u x = -o x u := fun x u => by simp only [o, opp_rev C x u, opp_rev C' x u]; ring
  have hubC : ∀ u y, T.Tri C u y → TileBound c0 (D.w (l C) + D.w (l u), D.nn (l C) (l u), 0, o C u * D.b) (D.w (l u) + D.w (l y), D.nn (l u) (l y), 0, o u y * D.b)
      (D.w (l y) + D.w (l C), D.nn (l y) (l C), 0, o y C * D.b) (D.p (l C) + D.p (l u) + D.p (l y) - (o C u + o u y + o y C) * D.B) := fun u y t => by
    obtain ⟨e1, e2, e3, e4, e5⟩ := F.opp_in r t
    have uC' : u ≠ C' := fun h => na (h ▸ t.xu)
    have yC' : y ≠ C' := fun h => na (h ▸ r.rev t.yx)
    have f1 := F'.opp_out r t yC'
    have f2 := F'.opp_out r t.rot ne
    have f3 := F'.opp_out r t.rot.rot uC'
    have z : isD (l C) = false := by rw [lC]; rfl
    simp only [mk, z, Bool.false_and, Bool.and_false, Bool.false_eq_true, if_false] at f1 f2 f3 e4 e5
    have mem {v} (a : isC (l v) = true) (b : v ≠ C) (c : v ≠ C') : l v ∈ [3, 4, 5] := by
      have := nz b c; simp only [List.mem_cons, List.not_mem_nil, or_false, isC, Bool.or_eq_true, beq_iff_eq] at this a ⊢; tauto
    have q := rows _ (List.mem_append_left _ (Twin.mem_hubs (h := isD) (mem e4 (r.ne t.xu).symm uC') (mem e5 (r.ne t.yx) yC') (by rw [e4, e5]; rfl)))
    simp only [o, e1, e2, e3, f1, f2, f3, lC]
    simpa only [Holds, Twin.sd, add_zero, zero_add, zero_mul] using q
  have hubC' : ∀ u y, T.Tri C' u y → TileBound c0 (D.w (l C') + D.w (l u), D.nn (l C') (l u), 0, o C' u * D.b) (D.w (l u) + D.w (l y), D.nn (l u) (l y), 0, o u y * D.b)
      (D.w (l y) + D.w (l C'), D.nn (l y) (l C'), 0, o y C' * D.b) (D.p (l C') + D.p (l u) + D.p (l y) - (o C' u + o u y + o y C') * D.B) := fun u y t => by
    obtain ⟨e1, e2, e3, e4, e5⟩ := F'.opp_in r t
    have uC' : u ≠ C := fun h => na' (h ▸ t.xu)
    have yC' : y ≠ C := fun h => na' (h ▸ r.rev t.yx)
    have f1 := F.opp_out r t yC'
    have f2 := F.opp_out r t.rot (Ne.symm ne)
    have f3 := F.opp_out r t.rot.rot uC'
    have z : isC (l C') = false := by rw [lC']; rfl
    simp only [mk, z, Bool.false_and, Bool.and_false, Bool.false_eq_true, if_false] at f1 f2 f3 e4 e5
    have mem {v} (a : isD (l v) = true) (b : v ≠ C) (c : v ≠ C') : l v ∈ [3, 4, 5] := by
      have := nz b c; simp only [List.mem_cons, List.not_mem_nil, or_false, isD, Bool.or_eq_true, beq_iff_eq] at this a ⊢; tauto
    have q := rows _ (List.mem_append_right _ (List.mem_append_left _ (Twin.mem_hubs (h := isC) (mem e4 uC' (r.ne t.xu).symm) (mem e5 yC' (r.ne t.yx)) (by rw [e4, e5]; rfl))))
    simp only [o, e1, e2, e3, f1, f2, f3, lC', add_comm (if _ then (-1 : ℤ) else 0) 1]
    simpa only [Holds, Twin.sd, add_zero, zero_add, zero_mul] using q
  have ordT : ∀ x u y, T.Tri x u y → x ≠ C → x ≠ C' → u ≠ C → u ≠ C' → y ≠ C → y ≠ C' → TileBound c0 (D.w (l x) + D.w (l u), D.nn (l x) (l u), 0, o x u * D.b)
      (D.w (l u) + D.w (l y), D.nn (l u) (l y), 0, o u y * D.b) (D.w (l y) + D.w (l x), D.nn (l y) (l x), 0, o y x * D.b)
      (D.p (l x) + D.p (l u) + D.p (l y) - (o x u + o u y + o y x) * D.B) := fun x u y t hx hx' hu hu' hy hy' => by
    have tw : ∀ {x u y}, T.Tri x u y → y ≠ C → y ≠ C' → ¬ (l x = 5 ∧ l u = 5) := fun {x u y} t hy hy' h => by
      have a := (r.rim_three h3 ((fC x).mp (by rw [h.1]; rfl)) ((fC u).mp (by rw [h.2]; rfl)) t.xu).resolve_left (by rw [t.a.next]; exact hy)
      have b := (r.rim_three h3' ((fD x).mp (by rw [h.1]; rfl)) ((fD u).mp (by rw [h.2]; rfl)) t.xu).resolve_left (by rw [t.a.next]; exact hy')
      exact ne (a.symm.trans b)
    have k1 := H.three_link hN h3 t
    have k2 := H.three_link hN h3' t
    rw [← fC, ← fC, ← fC] at k1
    rw [← fD, ← fD, ← fD] at k2
    have ok : Twin.okO (l x) (l u) (l y) = true := Twin.okO_of k1 k2 (tw t hy hy') (tw t.rot hx hx') (tw t.rot.rot hu hu')
    have q := rows _ (List.mem_append_right _ (List.mem_append_right _ (Twin.mem_ords (nz hx hx') (nz hu hu') (nz hy hy') ok)))
    simp only [o, F.opp_out r t hy, F.opp_out r t.rot hx, F.opp_out r t.rot.rot hu, F'.opp_out r t hy', F'.opp_out r t.rot hx', F'.opp_out r t.rot.rot hu']
    simpa only [Holds, Twin.sd, Twin.out] using q
  obtain ⟨⟨n0, n1, n2⟩, w0, stC, low, le, lt⟩ := num
  have rot {x u y : Fin N} (h : TileBound c0 (D.w (l u) + D.w (l y), D.nn (l u) (l y), 0, o u y * D.b) (D.w (l y) + D.w (l x), D.nn (l y) (l x), 0, o y x * D.b)
      (D.w (l x) + D.w (l u), D.nn (l x) (l u), 0, o x u * D.b) (D.p (l u) + D.p (l y) + D.p (l x) - (o u y + o y x + o x u) * D.B)) :
      TileBound c0 (D.w (l x) + D.w (l u), D.nn (l x) (l u), 0, o x u * D.b) (D.w (l u) + D.w (l y), D.nn (l u) (l y), 0, o u y * D.b)
        (D.w (l y) + D.w (l x), D.nn (l y) (l x), 0, o y x * D.b) (D.p (l x) + D.p (l u) + D.p (l y) - (o x u + o u y + o y x) * D.B) := by
    rw [show D.p (l x) + D.p (l u) + D.p (l y) - (o x u + o u y + o y x) * D.B = D.p (l u) + D.p (l y) + D.p (l x) - (o u y + o y x + o x u) * D.B by ring]
    exact TileBound.rot' (TileBound.rot' h)
  have all : ∀ x u y, T.Tri x u y → TileBound c0 (D.w (l x) + D.w (l u), D.nn (l x) (l u), 0, o x u * D.b) (D.w (l u) + D.w (l y), D.nn (l u) (l y), 0, o u y * D.b)
      (D.w (l y) + D.w (l x), D.nn (l y) (l x), 0, o y x * D.b) (D.p (l x) + D.p (l u) + D.p (l y) - (o x u + o u y + o y x) * D.B) := fun x u y t => by
    by_cases a : x = C
    · subst a; exact hubC _ _ t
    by_cases b : x = C'
    · subst b; exact hubC' _ _ t
    by_cases c : u = C
    · subst c; exact rot (hubC _ _ t.rot)
    by_cases d : u = C'
    · subst d; exact rot (hubC' _ _ t.rot)
    by_cases e : y = C
    · subst e; exact rot (rot (hubC _ _ t.rot.rot))
    by_cases f : y = C'
    · subst f; exact rot (rot (hubC' _ _ t.rot.rot))
    exact ordT _ _ _ t a b c d e f
  have a := Tammes.sum_corners r H.toMetric s h1 (fun v => D.w (l v)) (fun x u => D.nn (l x) (l u)) (fun _ _ => 0) (fun x u => o x u * D.b) (fun x _ => D.p (l x))
    (fun x u => o x u * D.B) (fun _ _ => by unfold Twin.nn; split_ifs <;> first | exact le_rfl | assumption) (fun _ _ => le_rfl) (fun _ _ _ => D.nn_comm _ _) (fun _ _ _ => rfl)
    (fun x u _ => by simp only [oneg x u]; ring) (fun x u _ => by simp only [oneg x u]; ring)
    (fun x u y t => by
      rw [show o x u * D.B + o u y * D.B + o y x * D.B = (o x u + o u y + o y x) * D.B by ring]; exact all x u y t)
  have l6 v : l v < 6 := by rw [hl]; dsimp only; split_ifs <;> omega
  have b := H.fin_sum (w := fun v => D.w (l v)) (p := fun v => D.p (l v)) (Z := 0) (m := fun v => m + (((if T.edge C v then mU - m else 0) + if T.edge C' v then mU - m else 0) +
      ((if v = C then mC - m else 0) + if v = C' then mC - m else 0))) (fun v => w0 _ (l6 v)) (by simpa only [sum_const, nsmul_eq_mul, add_zero] using a) lam fun v => by
      show _ ≤ D.st lam (l v) (T.nbr v).card
      have q := low _ (deg v) (r.degree v)
      by_cases c : v = C
      · subst c
        rw [if_neg fun h => r.ne h rfl, if_neg na', if_pos rfl, if_neg ne, lC, h3]; linarith
      by_cases d : v = C'
      · subst d
        rw [if_neg na, if_neg fun h => r.ne h rfl, if_neg (Ne.symm ne), if_pos rfl, lC', h3']; linarith
      rw [if_neg c, if_neg d]
      by_cases x : T.edge C v
      · have : l v = 3 ∨ l v = 5 := by have := (fC v).mpr x; simpa [isC] using this
        rw [if_pos x]
        rcases this with h | h <;> rw [h] <;> split_ifs <;> linarith [q.2.2.1, q.2.2.2.1, q.2.2.2.2]
      by_cases y : T.edge C' v
      · have : l v = 4 ∨ l v = 5 := by have := (fD v).mpr y; simpa [isD] using this
        rw [if_neg x, if_pos y]
        rcases this with h | h <;> rw [h] <;> linarith [q.2.2.1, q.2.2.2.1, q.2.2.2.2]
      rw [if_neg x, if_neg y]
      by_cases z : (T.nbr v).card < 6
      · have h : l v = 1 := by rw [hl]; simp only [c, d, x, y, z, or_self, if_false, if_true]
        rw [h]; linarith [q.1 z]
      · have h : l v = 2 := by rw [hl]; simp only [c, d, x, y, z, or_self, if_false]
        rw [h]; linarith [q.2.1 (not_lt.mp z)]
  have cnt {C : Fin N} (h : (T.nbr C).card = 3) : ∑ v, (if T.edge C v then mU - m else 0) = 3 * (mU - m) := by
    rw [← sum_filter]
    have : (univ.filter fun v => T.edge C v) = T.nbr C := by ext v; simp [Hull27.Atlas.mem_nbr]
    rw [this, sum_const, h, nsmul_eq_mul]; rfl
  simp only [sum_add_distrib, cnt h3, cnt h3', sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_ite_eq', mem_univ, if_true] at b
  linarith

end Tammes
