import Tammes.MainDeg
import N19.Three
import N19.Gate3
import N19.Del3

/-! # 19 points: the whole search (worker E)

`deg3`: a hull with a vertex of degree 3 is one of the 43 maps `left3`, or its mirror image is: the word of the vertex (N19/Gate3.lean, worker B) and the deletion of the vertex
(N19/Del3.lean, worker A). `search_of`: together with the search for the degrees 4 to 7 and the search from a vertex of degree 8 (worker C) this is the whole search. -/

namespace N19
open Tammes Hull27 Finset
variable {T : Atlas 19} {Y : Fin 19 → V} {R g : Fin 19 → Fin 19 → ℝ}

/-- the degrees of the three neighbours, and the numbers of the vertices of each degree, in the form of the deletion -/
theorem rim_ext (r : T.Regular) {h : Fin 19} (h3 : (T.nbr h).card = 3) (reg : ∀ v, v ≠ h → 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) {n : List ℕ} {W : List (List ℕ)} (m : (n, W) ∈ roots3)
    (cn : Gen.Counts T n) {u : Fin 19} (e : T.edge h u) {x : List ℕ} (hx : x ∈ W) (hw : T.word h u ∈ Gen.imgs x) :
    (∀ v, T.edge h v → (T.nbr v).card = 6 ∨ (T.nbr v).card = 7) ∧ (∀ v, v ≠ h → ¬T.edge h v → (T.nbr v).card = 5 ∨ (T.nbr v).card = 6) ∧
    (∃ v, T.edge h v ∧ (T.nbr v).card = 6) ∧ ∃ v, T.edge h v ∧ (T.nbr v).card = 7 := by
  classical
  have im := Atlas.ringAt_image r e
  have ij := Atlas.ringAt_injOn r e
  have w : T.word h u = [(T.nbr (T.ringAt h u 0)).card, (T.nbr (T.ringAt h u 1)).card, (T.nbr (T.ringAt h u 2)).card] := by unfold Atlas.word; rw [h3]; rfl
  rw [h3] at im ij
  rw [w] at hw
  have e0 := Atlas.ringAt_edge r e 0
  have e1 := Atlas.ringAt_edge r e 1
  have e2 := Atlas.ringAt_edge r e 2
  have n01 : T.ringAt h u 0 ≠ T.ringAt h u 1 := fun q => absurd (ij (by simp) (by simp) q) (by norm_num)
  have n02 : T.ringAt h u 0 ≠ T.ringAt h u 2 := fun q => absurd (ij (by simp) (by simp) q) (by norm_num)
  have n12 : T.ringAt h u 1 ≠ T.ringAt h u 2 := fun q => absurd (ij (by simp) (by simp) q) (by norm_num)
  have all : ∀ v, T.edge h v → v = T.ringAt h u 0 ∨ v = T.ringAt h u 1 ∨ v = T.ringAt h u 2 := fun v hv => by
    have : v ∈ (range 3).image (T.ringAt h u) := by rw [im]; exact Atlas.mem_nbr.mpr hv
    obtain ⟨i, hi, rfl⟩ := mem_image.mp this
    have := mem_range.mp hi
    interval_cases i <;> simp
  generalize T.ringAt h u 0 = a at *
  generalize T.ringAt h u 1 = b at *
  generalize T.ringAt h u 2 = c at *
  have c4 := cn 4 (by norm_num) (by norm_num)
  have c7 := cn 7 (by norm_num) (by norm_num)
  have four v (hv : v ≠ h) (z : n.getD (4 - 4) 0 = 0) : (T.nbr v).card ≠ 4 := fun q => by
    rw [z] at c4
    exact absurd (mem_filter.mpr ⟨mem_univ v, q⟩) (by rw [card_eq_zero.mp c4]; simp)
  have sev (l : Finset (Fin 19)) (hl : ∀ v ∈ l, (T.nbr v).card = 7) : l.card ≤ n.getD (7 - 4) 0 := by
    rw [← c7]; exact card_le_card fun v hv => mem_filter.mpr ⟨mem_univ v, hl v hv⟩
  have fin (z : n.getD (4 - 4) 0 = 0) (rim : ∀ v, T.edge h v → (T.nbr v).card = 6 ∨ (T.nbr v).card = 7) (no : ∀ v, ¬T.edge h v → (T.nbr v).card ≠ 7) (s6 : ∃ v, T.edge h v ∧ (T.nbr v).card = 6)
      (s7 : ∃ v, T.edge h v ∧ (T.nbr v).card = 7) : (∀ v, T.edge h v → (T.nbr v).card = 6 ∨ (T.nbr v).card = 7) ∧ (∀ v, v ≠ h → ¬T.edge h v → (T.nbr v).card = 5 ∨ (T.nbr v).card = 6) ∧
      (∃ v, T.edge h v ∧ (T.nbr v).card = 6) ∧ ∃ v, T.edge h v ∧ (T.nbr v).card = 7 := by
    refine ⟨rim, fun v hv ev => ?_, s6, s7⟩
    have := reg v hv
    have := four v hv z
    have := no v ev
    omega
  have one (k : n.getD (7 - 4) 0 = 1) {p v : Fin 19} (hp : T.edge h p) (d : (T.nbr p).card = 7) (ev : ¬T.edge h v) : (T.nbr v).card ≠ 7 := fun q => by
    have := sev {p, v} (by simp [d, q])
    have ne : p ≠ v := by rintro rfl; exact ev hp
    rw [k, card_pair ne] at this
    omega
  have two (k : n.getD (7 - 4) 0 = 2) {p q v : Fin 19} (hp : T.edge h p) (hq : T.edge h q) (ne : p ≠ q) (d : (T.nbr p).card = 7) (d' : (T.nbr q).card = 7) (ev : ¬T.edge h v) :
      (T.nbr v).card ≠ 7 := fun t => by
    have := sev {p, q, v} (by simp [d, d', t])
    have n1 : p ≠ v := by rintro rfl; exact ev hp
    have n2 : q ≠ v := by rintro rfl; exact ev hq
    rw [k, card_eq_three.mpr ⟨p, q, v, ne, n1, n2, rfl⟩] at this
    omega
  have i1 : ∀ l ∈ Gen.imgs [6, 6, 7], l = [6, 6, 7] ∨ l = [6, 7, 6] ∨ l = [7, 6, 6] := by decide
  have i2 : ∀ l ∈ Gen.imgs [6, 7, 7], l = [6, 7, 7] ∨ l = [7, 7, 6] ∨ l = [7, 6, 7] := by decide
  simp only [roots3, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at m
  rcases m with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> obtain rfl := List.mem_singleton.mp hx
  · rcases i1 _ hw with q | q | q <;> simp only [List.cons.injEq, and_true] at q <;> obtain ⟨da, db, dc⟩ := q <;>
      refine fin rfl (fun v hv => by rcases all v hv with rfl | rfl | rfl <;> omega) ?_ ?_ ?_
    · exact fun v => one rfl e2 dc
    · exact ⟨_, e0, da⟩
    · exact ⟨_, e2, dc⟩
    · exact fun v => one rfl e1 db
    · exact ⟨_, e0, da⟩
    · exact ⟨_, e1, db⟩
    · exact fun v => one rfl e0 da
    · exact ⟨_, e1, db⟩
    · exact ⟨_, e0, da⟩
  · rcases i2 _ hw with q | q | q <;> simp only [List.cons.injEq, and_true] at q <;> obtain ⟨da, db, dc⟩ := q <;>
      refine fin rfl (fun v hv => by rcases all v hv with rfl | rfl | rfl <;> omega) ?_ ?_ ?_
    · exact fun v => two rfl e1 e2 n12 db dc
    · exact ⟨_, e0, da⟩
    · exact ⟨_, e1, db⟩
    · exact fun v => two rfl e0 e1 n01 da db
    · exact ⟨_, e2, dc⟩
    · exact ⟨_, e0, da⟩
    · exact fun v => two rfl e0 e2 n02 da dc
    · exact ⟨_, e1, db⟩
    · exact ⟨_, e0, da⟩

/-- **A hull with a vertex of degree 3** is one of the 43 maps `left3`, or its mirror image is. -/
theorem deg3 (H : IsHull T c0 Y R g) (s : Sep c0 Y) {h : Fin 19} (h3 : (T.nbr h).card = 3) (reg : ∀ v, v ≠ h → 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) :
    ∃ l ∈ left3, ∃ σ, Shows T σ l ∨ Shows T.flip σ l := by
  obtain ⟨n, W, m, cn, u, e, x, hx, hw⟩ := words3 H s h3 reg fun _ e => five_le H s h3 e
  obtain ⟨rim, ext, six, sev⟩ := rim_ext H.sphere.toRegular h3 reg m cn e hx hw
  exact found3 H.sphere H.linked H.degsum h3 (clique3 H s h3) rim ext six sev

/-- **The whole search** from the search for the degrees 4 to 7 and the search from a vertex of degree 8 -/
theorem search_of {L L8 : List (List (Triple 19))} (a : SSearchD c0 4 7 L) (b : SSearch8 c0 L8) : SSearch c0 (L ++ (L8 ++ left3)) := fun Y T R g s H => by
  rcases degrees H s with d | ⟨h, h8, d⟩ | ⟨h, h3, _, d⟩
  · obtain ⟨l, hl, e⟩ := a Y T R g s H d (clique H s fun v => (d v).1)
    exact ⟨l, List.mem_append_left _ hl, e⟩
  · obtain ⟨l, hl, e⟩ := b Y T R g s H (clique H s fun v => by
      by_cases q : v = h
      · rw [q, h8]; norm_num
      · exact (d v q).1) h h8 d
    exact ⟨l, List.mem_append_right _ (List.mem_append_left _ hl), e⟩
  · obtain ⟨l, hl, e⟩ := deg3 H s h3 d
    exact ⟨l, List.mem_append_right _ (List.mem_append_right _ hl), e⟩

end N19
#print axioms N19.deg3
#print axioms N19.search_of
