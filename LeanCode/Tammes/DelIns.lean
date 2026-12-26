import Tammes.GenDel
import Tammes.GenShow

/-! # The triangulations with a vertex of degree 3

`T` has `n + 1` vertices and a vertex `h` of degree 3, and `del T h` is a map `F` of a list with `n` vertices. Then `T` is the map `F` with a new vertex, label `n + 1`, in a tile. A table
says for every tile of every map `F` which map `G` of a second list this is, up to the numbering `g` and the mirror image; `rows` is the test of the table.
Tiles whose three corners have the same degree can be left out. -/

noncomputable section
open Finset
namespace Tammes.Hull27.Del
open Atlas Gen

/-! ## The test -/
def f3 (F j : ℕ) : ℕ × ℕ × ℕ := (fv F (3 * j), fv F (3 * j + 1), fv F (3 * j + 2))
def code (x y z : ℕ) : ℕ := x + 32 * y + 1024 * z
/-- the set of the tiles of a list, each in its three positions -/
def setOf : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | t :: l => 2 ^ code t.1 t.2.1 t.2.2 ||| (2 ^ code t.2.1 t.2.2 t.1 ||| (2 ^ code t.2.2 t.1 t.2.1 ||| setOf l))
/-- `t` has no dart of the tile `s` -/
def apart (s t : ℕ × ℕ × ℕ) : Bool :=
  !(t.1 == s.1 && t.2.1 == s.2.1) && (!(t.1 == s.2.1 && t.2.1 == s.2.2) && !(t.1 == s.2.2 && t.2.1 == s.1))
/-- the tiles after the insertion of the vertex `n + 1` in the tile `s` -/
def insL (n F : ℕ) (s : ℕ × ℕ × ℕ) : List (ℕ × ℕ × ℕ) :=
  (s.1, s.2.1, n + 1) :: (s.2.1, s.2.2, n + 1) :: (s.2.2, s.1, n + 1) :: ((List.range (fc n)).map (f3 F)).filter (apart s)
def pe (g x : ℕ) : ℕ := g / 32 ^ x % 32
/-- `g` numbers `1 .. n` -/
def permB (g n : ℕ) : Bool := (List.range n).all fun x => Nat.ble 1 (pe g (x + 1)) && Nat.ble (pe g (x + 1)) n && (List.range x).all fun y => !(pe g (x + 1) == pe g (y + 1))
def fits (S n G g : ℕ) (m : Bool) : Bool := (List.range (fc n)).all fun j => Nat.testBit S
  (bif m then code (pe g (fv G (3 * j + 2))) (pe g (fv G (3 * j + 1))) (pe g (fv G (3 * j)))
    else code (pe g (fv G (3 * j))) (pe g (fv G (3 * j + 1))) (pe g (fv G (3 * j + 2))))
def insB (n F i G g : ℕ) (m : Bool) : Bool := permB g (n + 1) && fits (setOf (insL n F (f3 F i))) (n + 1) G g m
/-- the degree of the vertex `a` -/
def cnt (n F a : ℕ) : ℕ := ((List.range (fc n)).map fun j => (if fv F (3 * j) = a then 1 else 0) + (if fv F (3 * j + 1) = a then 1 else 0) + (if fv F (3 * j + 2) = a then 1 else 0)).sum
def same (n F : ℕ) (s : ℕ × ℕ × ℕ) : Bool := cnt n F s.1 == cnt n F s.2.1 && cnt n F s.2.1 == cnt n F s.2.2
def row (n F HG nG : ℕ) : List (ℕ × ℕ) → ℕ → Bool
  | [], i => i == fc n
  | q :: l, i => (bif q.1 == 0 then same n F (f3 F i) else Nat.blt ((q.1 - 1) / 2) nG && insB n F i (hullAt (24 * fc (n + 1)) HG ((q.1 - 1) / 2)) q.2 ((q.1 - 1) % 2 == 1)) && row n F HG nG l (i + 1)
def rows (n HH HG nG : ℕ) : List (List (ℕ × ℕ)) → ℕ → Bool
  | [], _ => true
  | r :: l, k => row n (hullAt (24 * fc n) HH k) HG nG r 0 && rows n HH HG nG l (k + 1)

/-! ## Its meaning -/
theorem mem_setOf : ∀ {l : List (ℕ × ℕ × ℕ)} {c : ℕ}, (setOf l).testBit c = true → ∃ t ∈ l, c = code t.1 t.2.1 t.2.2 ∨ c = code t.2.1 t.2.2 t.1 ∨ c = code t.2.2 t.1 t.2.1
  | [], c, h => by simp [setOf] at h
  | t :: l, c, h => by
    simp only [setOf, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at h
    rcases h with h | h | h | h
    · exact ⟨t, by simp, Or.inl h.symm⟩
    · exact ⟨t, by simp, Or.inr (Or.inl h.symm)⟩
    · exact ⟨t, by simp, Or.inr (Or.inr h.symm)⟩
    · obtain ⟨s, hs, H⟩ := mem_setOf h; exact ⟨s, by simp [hs], H⟩

theorem code_inj {x y z a b c : ℕ} (hx : x < 32) (hy : y < 32) (ha : a < 32) (hb : b < 32) (h : code x y z = code a b c) : x = a ∧ y = b ∧ z = c := by
  unfold code at h; omega
theorem pe_lt (g x : ℕ) : pe g x < 32 := Nat.mod_lt _ (by norm_num)

theorem row_ok {n F HG nG : ℕ} : ∀ {l : List (ℕ × ℕ)} {i : ℕ}, row n F HG nG l i = true → ∀ j, i ≤ j → j < fc n →
    same n F (f3 F j) = true ∨ ∃ r < nG, ∃ m g, insB n F j (hullAt (24 * fc (n + 1)) HG r) g m = true
  | [], i, h, j, h1, h2 => by have : i = fc n := by simpa [row] using h
                              omega
  | q :: l, i, h, j, h1, h2 => by
    rw [row, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · have h := h.1
      cases e : (q.1 == 0) with
      | true => rw [e] at h; exact Or.inl h
      | false =>
        rw [e, cond_false, Bool.and_eq_true] at h
        exact Or.inr ⟨_, Nat.le_of_ble_eq_true h.1, _, _, h.2⟩
    · exact row_ok h.2 j h1 h2
theorem rows_ok {n HH HG nG : ℕ} : ∀ {l : List (List (ℕ × ℕ))} {k : ℕ}, rows n HH HG nG l k = true → ∀ q, k ≤ q → q < k + l.length → ∀ j < fc n,
    same n (hullAt (24 * fc n) HH q) (f3 (hullAt (24 * fc n) HH q) j) = true ∨ ∃ r < nG, ∃ m g, insB n (hullAt (24 * fc n) HH q) j (hullAt (24 * fc (n + 1)) HG r) g m = true
  | [], k, h, q, h1, h2 => by simp at h2; omega
  | r :: l, k, h, q, h1, h2 => by
    rw [rows, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · exact fun j hj => row_ok h.1 j (Nat.zero_le _) hj
    · exact rows_ok h.2 q h1 (by rw [List.length_cons] at h2; omega)

variable {n : ℕ} [NeZero n] {F G g i : ℕ} {m : Bool} {A : Atlas n} {σ : Equiv.Perm (Fin n)}

/-- the vertex with the label `x`, `1 ≤ x ≤ n` -/
def lab (σ : Equiv.Perm (Fin n)) (x : ℕ) : Fin n := σ (Fin.ofNat n (x - 1))
theorem lab_inj (x y : ℕ) (x1 : 1 ≤ x) (x2 : x ≤ n) (y1 : 1 ≤ y) (y2 : y ≤ n) (h : lab σ x = lab σ y) : x = y := by
  have := congrArg Fin.val (σ.injective h)
  rw [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
theorem labs {k : ℕ} (lb : Labs n F) (hk : k < 3 * fc n) : 1 ≤ fv F k ∧ fv F k ≤ n := by
  obtain ⟨a, a1, a2, e⟩ := lb k hk
  rw [fv, e, Nat.mul_div_cancel_left _ (by norm_num)]; exact ⟨a1, a2⟩
theorem mem_map {j : ℕ} (hj : j < fc n) : triOf n F j ∈ mapOf n F := List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
theorem shows_tri (S : Shows A σ (mapOf n F)) {j : ℕ} (hj : j < fc n) : A.Tri (lab σ (fv F (3 * j))) (lab σ (fv F (3 * j + 1))) (lab σ (fv F (3 * j + 2))) := S.tri _ (mem_map hj)

/-- the degree from the list -/
theorem card_cnt (S : Shows A σ (mapOf n F)) (lb : Labs n F) {a : ℕ} (a1 : 1 ≤ a) (a2 : a ≤ n) : (A.nbr (lab σ a)).card = cnt n F a := by
  classical
  have s := S.sum fun x _ => if x = lab σ a then 1 else 0
  have l : ∑ x, ∑ u ∈ A.nbr x, (if x = lab σ a then (1 : ℝ) else 0) = ((A.nbr (lab σ a)).card : ℝ) := by
    simp only [sum_const, nsmul_eq_mul, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true]
  rw [l] at s
  have q : ((cnt n F a : ℕ) : ℝ) = ((mapOf n F).map fun f => (if σ f.1 = lab σ a then (1 : ℝ) else 0) + (if σ f.2.1 = lab σ a then 1 else 0) + (if σ f.2.2 = lab σ a then 1 else 0)).sum := by
    unfold cnt mapOf
    rw [Nat.cast_list_sum, List.map_map, List.map_map]
    refine congrArg _ (List.map_congr_left fun j hj => ?_)
    have hj := List.mem_range.mp hj
    have e : ∀ k < 3 * fc n, (σ (Fin.ofNat n (byt F k / 8 - 1)) = lab σ a) = (fv F k = a) := fun k hk => propext ⟨fun h => lab_inj _ _ (labs lb hk).1 (labs lb hk).2 a1 a2 h, fun h => by rw [← h]; rfl⟩
    have c : ∀ k < 3 * fc n, (((if fv F k = a then 1 else 0 : ℕ)) : ℝ) = if σ (Fin.ofNat n (byt F k / 8 - 1)) = lab σ a then (1 : ℝ) else 0 := fun k hk => by
      by_cases q : fv F k = a
      · rw [if_pos q, if_pos ((e k hk).symm ▸ q), Nat.cast_one]
      · rw [if_neg q, if_neg ((e k hk).symm ▸ q), Nat.cast_zero]
    show (((if fv F (3 * j) = a then 1 else 0) + (if fv F (3 * j + 1) = a then 1 else 0) + (if fv F (3 * j + 2) = a then 1 else 0) : ℕ) : ℝ) = _
    rw [Nat.cast_add, Nat.cast_add, c _ (by omega), c _ (by omega), c _ (by omega)]; rfl
  exact_mod_cast s.trans q.symm

variable {T : Atlas (n + 1)} {h : Fin (n + 1)}

/-- the tile of the list that contained `h` -/
theorem find_rim (D : Hyp T h) (S : Shows (del T h) σ (mapOf n F)) :
    ∃ i < fc n, Rim T h (h.succAbove (lab σ (fv F (3 * i)))) (h.succAbove (lab σ (fv F (3 * i + 1)))) (h.succAbove (lab σ (fv F (3 * i + 2)))) := by
  obtain ⟨a, b, c, R⟩ := D.rim
  have t := tri_rim R
  have mem := List.count_pos_iff.mp (by rw [S.all a b t.a.edge]; norm_num : 0 < _)
  obtain ⟨f, hf, hd⟩ := List.mem_flatMap.mp mem
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hf
  have hi := List.mem_range.mp hi
  refine ⟨i, hi, ?_⟩
  have q := shows_tri S hi
  have go : ∀ {x y z : Fin n}, (del T h).Tri x y z → σ.symm a = σ.symm x → σ.symm b = σ.symm y → a = x ∧ b = y ∧ c = z := fun {x y z} q h1 h2 => by
    obtain rfl := σ.symm.injective h1; obtain rfl := σ.symm.injective h2
    exact ⟨rfl, rfl, t.a.next.symm.trans q.a.next⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hd
  rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨rfl, rfl, rfl⟩ := go q (by rw [h1]; simp [lab, triOf, fv]) (by rw [h2]; simp [lab, triOf, fv]); exact R
  · obtain ⟨rfl, rfl, rfl⟩ := go q.rot (by rw [h1]; simp [lab, triOf, fv]) (by rw [h2]; simp [lab, triOf, fv]); exact R.rot.rot
  · obtain ⟨rfl, rfl, rfl⟩ := go q.rot.rot (by rw [h1]; simp [lab, triOf, fv]) (by rw [h2]; simp [lab, triOf, fv]); exact R.rot

/-- **`T` is the map `G`** -/
theorem ins_fit (n32 : n + 1 < 32) (D : Hyp T h) (S : Shows (del T h) σ (mapOf n F)) (lb : Labs n F) (lG : Labs (n + 1) G) (hi : i < fc n)
    (R : Rim T h (h.succAbove (lab σ (fv F (3 * i)))) (h.succAbove (lab σ (fv F (3 * i + 1)))) (h.succAbove (lab σ (fv F (3 * i + 2)))))
    (ok : insB n F i G g m = true) : Fit T G ∨ Fit T.flip G := by
  obtain ⟨pm, ft⟩ := Bool.and_eq_true _ _ ▸ ok
  have L := fun k hk => labs (n := n) (k := k) lb hk
  let P : ℕ × ℕ × ℕ → Prop := fun t => T.Tri (lift h (lab σ) t.1) (lift h (lab σ) t.2.1) (lift h (lab σ) t.2.2)
  have all : ∀ t ∈ insL n F (f3 F i), P t ∧ t.1 < 32 ∧ t.2.1 < 32 ∧ t.2.2 < 32 := by
    intro t ht
    have a := L (3 * i) (by omega); have b := L (3 * i + 1) (by omega); have c := L (3 * i + 2) (by omega)
    simp only [insL, List.mem_cons] at ht
    rcases ht with rfl | rfl | rfl | ht
    · exact ⟨R.lift_tri a.2 b.2, by simp only [f3]; omega, by simp only [f3]; omega, by simp only; omega⟩
    · exact ⟨R.rot.lift_tri b.2 c.2, by simp only [f3]; omega, by simp only [f3]; omega, by simp only; omega⟩
    · exact ⟨R.rot.rot.lift_tri c.2 a.2, by simp only [f3]; omega, by simp only [f3]; omega, by simp only; omega⟩
    · obtain ⟨ht, ap⟩ := List.mem_filter.mp ht
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ht
      have hj := List.mem_range.mp hj
      have x := L (3 * j) (by omega); have y := L (3 * j + 1) (by omega); have z := L (3 * j + 2) (by omega)
      refine ⟨D.lift_tri lab_inj R a b c x y z (shows_tri S hj) ?_, by simp only [f3]; omega, by simp only [f3]; omega, by simp only [f3]; omega⟩
      simpa [apart, f3, not_and_or, imp_iff_not_or] using ap
  have pg : ∀ x, 1 ≤ x → x ≤ n + 1 → 1 ≤ pe g x ∧ pe g x ≤ n + 1 ∧ ∀ y, 1 ≤ y → y < x → pe g x ≠ pe g y := by
    intro x h1 h2
    have := List.all_eq_true.mp pm (x - 1) (List.mem_range.mpr (by omega))
    rw [Nat.sub_add_cancel h1, Bool.and_eq_true, Bool.and_eq_true] at this
    refine ⟨Nat.le_of_ble_eq_true this.1.1, Nat.le_of_ble_eq_true this.1.2, fun y y1 y2 e => ?_⟩
    have := List.all_eq_true.mp this.2 (y - 1) (List.mem_range.mpr (by omega))
    rw [Nat.sub_add_cancel y1, e] at this; simp at this
  have inj : ∀ x y, 1 ≤ x → x ≤ n + 1 → 1 ≤ y → y ≤ n + 1 → lift h (lab σ) (pe g x) = lift h (lab σ) (pe g y) → x = y := by
    intro x y x1 x2 y1 y2 e
    have e := lift_inj lab_inj _ _ (pg x x1 x2).1 (pg x x1 x2).2.1 (pg y y1 y2).1 (pg y y1 y2).2.1 e
    rcases lt_trichotomy x y with l | l | l
    · exact absurd e.symm ((pg y y1 y2).2.2 x x1 l)
    · exact l
    · exact absurd e ((pg x x1 x2).2.2 y y1 l)
  have tr : ∀ x y z, (setOf (insL n F (f3 F i))).testBit (code (pe g x) (pe g y) (pe g z)) = true →
      T.Tri (lift h (lab σ) (pe g x)) (lift h (lab σ) (pe g y)) (lift h (lab σ) (pe g z)) := by
    intro x y z q
    obtain ⟨t, ht, q⟩ := mem_setOf q
    obtain ⟨p, h1, h2, h3⟩ := all t ht
    rcases q with q | q | q
    · obtain ⟨e1, e2, e3⟩ := code_inj (pe_lt _ _) (pe_lt _ _) h1 h2 q; rw [e1, e2, e3]; exact p
    · obtain ⟨e1, e2, e3⟩ := code_inj (pe_lt _ _) (pe_lt _ _) h2 h3 q; rw [e1, e2, e3]; exact p.rot
    · obtain ⟨e1, e2, e3⟩ := code_inj (pe_lt _ _) (pe_lt _ _) h3 h1 q; rw [e1, e2, e3]; exact p.rot.rot
  have ft := fun j hj => List.all_eq_true.mp ft j (List.mem_range.mpr hj)
  cases m with
  | false => exact Or.inl ⟨fun x => lift h (lab σ) (pe g x), inj, fun j hj => tr _ _ _ (ft j hj)⟩
  | true => exact Or.inr ⟨fun x => lift h (lab σ) (pe g x), inj, fun j hj => (tr _ _ _ (ft j hj)).flip.rot.rot⟩

/-! ## The mirror image -/
omit [NeZero n] in
theorem Rim.flip {x u y : Fin (n + 1)} (R : Rim T h x u y) : Rim T.flip h y u x := ⟨R.b.flip, R.a.flip, R.c.flip⟩
omit [NeZero n] in
theorem Hyp.flip (D : Hyp T h) : Hyp T.flip h := by
  have e : ∀ v, T.flip.nbr v = T.nbr v := fun v => by ext u; simp only [mem_nbr]; exact ⟨D.r.rev, D.r.rev⟩
  exact ⟨D.r.flip, by rw [e]; exact D.d3, fun v hv => by rw [e]; exact D.d4 v (D.r.rev hv)⟩
theorem shows_flip (D : Hyp T h) {L : List (Triple n)} (S : Shows (del T h).flip σ L) : Shows (del T.flip h) σ L where
  tri f hf := by
    have t := S.tri f hf
    refine D.flip.tri.mpr ?_
    rcases D.tri.mp t.unflip.rot.rot with t | R
    · exact Or.inl t.flip.rot.rot
    · exact Or.inr R.flip
  all x u e := S.all x u e

/-- the three corners of a tile of the list with equal degrees -/
theorem same_card (S : Shows A σ (mapOf n F)) (lb : Labs n F) (hi : i < fc n) (h : same n F (f3 F i) = true) :
    (A.nbr (lab σ (fv F (3 * i)))).card = (A.nbr (lab σ (fv F (3 * i + 1)))).card ∧ (A.nbr (lab σ (fv F (3 * i + 1)))).card = (A.nbr (lab σ (fv F (3 * i + 2)))).card := by
  have L := fun k hk => labs (n := n) (k := k) lb hk
  rw [card_cnt S lb (L _ (by omega)).1 (L _ (by omega)).2, card_cnt S lb (L _ (by omega)).1 (L _ (by omega)).2, card_cnt S lb (L _ (by omega)).1 (L _ (by omega)).2]
  simpa [same, f3] using h

/-- **All triangulations with a vertex of degree 3 whose neighbours do not all have the same degree** -/
theorem found_del (n32 : n + 1 < 32) (n4 : 4 ≤ n) {HH nH HG nG : ℕ} {tab : List (List (ℕ × ℕ))} (goodH : goodHulls n HH nH 0 = true) (goodG : goodHulls (n + 1) HG nG 0 = true)
    (len : tab.length = nH) (chk : rows n HH HG nG tab 0 = true) (D : Hyp T h) (deg : (∑ v, (T.nbr v).card) + 12 = 6 * (n + 1))
    (ne : ∃ u v, T.edge h u ∧ T.edge h v ∧ (T.nbr u).card ≠ (T.nbr v).card)
    (F : ∃ l ∈ mapsFrom n HH 0 nH, ∃ σ, Shows (del T h) σ l ∨ Shows (del T h).flip σ l) : ∃ l ∈ mapsFrom (n + 1) HG 0 nG, ∃ σ, Shows T σ l ∨ Shows T.flip σ l := by
  obtain ⟨l, hl, σ, F⟩ := F
  obtain ⟨k, hk, rfl⟩ := mem_mapsFrom.mp hl
  rw [Nat.zero_add] at F
  have lF := goodHulls_labs goodH k hk
  have key : ∀ {T : Atlas (n + 1)}, Hyp T h → (∑ v, (T.nbr v).card) + 12 = 6 * (n + 1) → (∃ u v, T.edge h u ∧ T.edge h v ∧ (T.nbr u).card ≠ (T.nbr v).card) →
      Shows (del T h) σ (mapOf n (hullAt (24 * fc n) HH k)) → ∃ l ∈ mapsFrom (n + 1) HG 0 nG, ∃ σ, Shows T σ l ∨ Shows T.flip σ l := by
    intro T D deg ne S
    obtain ⟨i, hi, R⟩ := find_rim D S
    rcases rows_ok chk k (Nat.zero_le _) (by omega) i hi with q | ⟨r, hr, m, g, q⟩
    · exfalso
      obtain ⟨u, v, hu, hv, ne⟩ := ne
      obtain ⟨e1, e2⟩ := same_card S lF hi q
      have c := fun j (e : T.edge h (h.succAbove j)) => (card_nbr D.r j).symm.trans (by rw [if_pos e])
      have r1 := c _ (D.r.rev R.a.b.edge |> fun e => D.r.rev R.b.b.edge |> fun _ => D.r.rev R.c.b.edge); have r2 := c _ (D.r.rev R.a.b.edge); have r3 := c _ (D.r.rev R.b.b.edge)
      rcases D.nbrs R hu with rfl | rfl | rfl <;> rcases D.nbrs R hv with rfl | rfl | rfl <;> omega
    · have lG := goodHulls_labs goodG r hr
      have dt := goodHulls_ok goodG r (Nat.zero_le _) (by omega)
      refine ⟨_, mem_mapsFrom.mpr ⟨r, hr, by rw [Nat.zero_add]⟩, ?_⟩
      rcases ins_fit n32 D S lF lG hi R q with f | f
      · obtain ⟨σ, f⟩ := shows_of D.r deg (by omega) lG dt f; exact ⟨σ, Or.inl f⟩
      · have e : ∀ v, T.flip.nbr v = T.nbr v := fun v => by ext u; simp only [mem_nbr]; exact ⟨D.r.rev, D.r.rev⟩
        obtain ⟨σ, f⟩ := shows_of D.r.flip (by simp only [e]; exact deg) (by omega) lG dt f; exact ⟨σ, Or.inr f⟩
  rcases F with S | S
  · exact key D deg ne S
  · have e : ∀ v, T.flip.nbr v = T.nbr v := fun v => by ext u; simp only [mem_nbr]; exact ⟨D.r.rev, D.r.rev⟩
    obtain ⟨u, v, hu, hv, ne⟩ := ne
    obtain ⟨l, hl, σ, q⟩ := key D.flip (by simp only [e]; exact deg) ⟨u, v, D.r.rev hu, D.r.rev hv, by rw [e, e]; exact ne⟩ (shows_flip D S)
    exact ⟨l, hl, σ, q.symm⟩

end Tammes.Hull27.Del
#print axioms Tammes.Hull27.Del.found_del
