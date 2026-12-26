import Tammes.DegThreeA
import Tammes.DegThreeB
import Tammes.DegThreeC
import Tammes.DegClique
import Tammes.DegHub
import Tammes.DegSlow
import N19.Pair

/-! # 19 points: a vertex of degree 3

At most one vertex of degree 3; then no vertex of degree 8, no neighbour of degree 4, and every 3-cycle is a tile or consists of its neighbours. Written by work/E/mkthree.py from
the integers of worker X4 (cert/work/x4/n19: adj4.rows, mix38-0, mix38-1, pre.json). -/

namespace N19
open Tammes Tammes.CertK Hull27
set_option maxRecDepth 100000

theorem holds_of {l : List Row} (h : rowsOK (tbOf 33 T32.rows) l = true) : ∀ r ∈ l, Holds c0 r := rows_sound grid32 (small_sound small32) (tbOf_ok idx33 (small_sound small32)) h

/-! ## Weights -/
/-- a transfer that depends on the labels of the ends -/
def sym (f : ℕ → ℕ → ℤ) (i j : ℕ) : ℤ := f (min i j) (max i j)
theorem sym_comm (f : ℕ → ℕ → ℤ) (i j : ℕ) : sym f i j = sym f j i := by unfold sym; rw [min_comm, max_comm]
def nc1 (D : Hub) : Hub := { D with nc := fun i => i == 1 || i == 2 }
def nc2 (D : Hub) : Hub := { D with nc := fun i => i == 2 }
theorem nc1_sym {D : Hub} (S : D.Sym) : (nc1 D).Sym := ⟨S.n, S.q, S.b, S.n0, S.q0⟩
theorem nc2_sym {D : Hub} (S : D.Sym) : (nc2 D).Sym := ⟨S.n, S.q, S.b, S.n0, S.q0⟩

/-- a neighbour of degree 4 -/
def four : Hub := nc1 (.of [(0, 300), (1, 200)] [(34, 0, 0, -65)])
def fourP : ℕ → ℤ | 0 => 45492600 | 1 => 15468428 | _ => 0
def fourB : ℕ → ℕ → ℤ := sym fun i j => if i = 1 ∧ j = 2 then 15566602 else 0
/-- a vertex of degree 8 that is not a neighbour -/
def far : Hub := nc2 (.of [(0, -14), (1, -64), (2, -43), (3, -43)] [(34, 7, 2, 0), (35, 7, 2, 0), (66, 11, 0, -9)])
def farP : ℕ → ℤ | 0 => -182597 | 1 => -4569172 | 2 => -3258595 | 3 => -3258595 | _ => 0
def farB : ℕ → ℕ → ℤ := fun i j => if i = 2 ∧ j = 2 then 469970 else 0
/-- a neighbour of degree 8 -/
def near8 : Hub := nc1 (.of [(0, -120), (1, -240), (2, -194), (3, -194), (4, -182), (5, -204)] [(34, 47, 0, -18), (35, 21, 3, 0), (66, 44, 0, -19), (67, 0, 8, 0), (99, 0, 8, 0), (68, 0, 4, 0), (100, 0, 4, 0), (69, 0, 11, 0), (101, 0, 11, 0), (133, 0, 7, 0), (165, 13, 8, 0)])
def nearP : ℕ → ℤ | 0 => -7297001 | 1 => -18185060 | 2 => -14706354 | 3 => -14706354 | 4 => -13792201 | 5 => -15456307 | _ => 0
def nearB : ℕ → ℕ → ℤ := sym fun i j => if i = 1 ∧ j = 2 then 1244702 else if i = 2 ∧ j = 2 then 901808 else 0
/-- two vertices of degree 3 -/
def twin : Twin where
  w | 0 => -150 | 1 => -230 | 2 => -256 | 3 => -245 | 4 => -245 | 5 => -245 | _ => 0
  p | 0 => -8593292 | 1 => -17427557 | 2 => -19402715 | 3 => -18572359 | 4 => -18572359 | 5 => -18572359 | _ => 0
  n := 29
  n1 := 53
  n2 := 97
  b := -11
  B := 461370

theorem four_ok : DegSlow.anyOK 33 T32.rows (four.list fourP fourB (fun _ _ => 0) [1, 2, 3, 4] okh4 oko4) = true := by decide +kernel
theorem far_ok : rowsOK (tbOf 33 T32.rows) (far.list farP farB (fun _ _ => 0) [1, 2, 3] (fun i j => i == 2 && j == 2) okoFar) = true := by decide +kernel
theorem near_ok : rowsOK (tbOf 33 T32.rows) (near8.list nearP nearB (fun i j => if i == 1 || j == 1 then 1468300 else 0) [1, 2, 3, 4, 5] okhNear okoNear) = true := by decide +kernel
theorem twin_ok : rowsOK (tbOf 33 T32.rows) twin.rows = true := by decide +kernel

variable {T : Atlas 19} {Y : Fin 19 → V} {R g : Fin 19 → Fin 19 → ℝ}

/-- **At most one vertex of degree 3** -/
theorem one_three (H : IsHull T c0 Y R g) (s : Sep c0 Y) {a b : Fin 19} (ha : (T.nbr a).card = 3) (hb : (T.nbr b).card = 3) : a = b :=
  Tammes.one_three twin c0_lt_one (by norm_num) (holds_of twin_ok) (K := 8) (lam := 18572359) (mC := 19730721345600) (mU := 10549308964480)
    (m := 11001921309824) (by decide +kernel) H s (le_eight H s) ha hb

/-- **A vertex of degree 3 has no neighbour of degree 4** (nor of degree 3) -/
theorem five_le (H : IsHull T c0 Y R g) (s : Sep c0 Y) {a b : Fin 19} (ha : (T.nbr a).card = 3) (e : T.edge a b) : 5 ≤ (T.nbr b).card := by
  have h3 := H.sphere.toRegular.degree b
  have n3 : (T.nbr b).card ≠ 3 := fun h => H.three_three (by norm_num) ha h e
  have n4 : (T.nbr b).card ≠ 4 := fun h => no_three_four four (nc1_sym (Hub.of_sym ..)) (fun _ => rfl) (sym_comm _) c0_lt_one (by norm_num) (DegSlow.any_sound grid32 four_ok) (by decide +kernel) H s ha h e
  omega

/-- **The degrees 3 and 8 do not occur together** -/
theorem no_eight (H : IsHull T c0 Y R g) (s : Sep c0 Y) {a : Fin 19} (ha : (T.nbr a).card = 3) (b : Fin 19) : (T.nbr b).card ≤ 7 := by
  have := le_eight H s b
  by_contra h
  have hb : (T.nbr b).card = 8 := by omega
  by_cases e : T.edge a b
  · exact no_three_near near8 (nc1_sym (Hub.of_sym ..)) (fun _ => rfl) (sym_comm _) c0_lt_one (by norm_num) (holds_of near_ok) (K := 8) (lam := 14715335) (m := 8733312259328)
      (mW := 8335835726976) (by decide +kernel) H s (le_eight H s) ha hb e
  · exact no_three_far far (nc2_sym (Hub.of_sym ..)) (fun _ => rfl) (fun i j => by unfold farB; simp only [and_comm]) c0_lt_one (by norm_num) (holds_of far_ok) (K := 8) (lam := 3258597)
      (m := 1845246259072) (by decide +kernel) H s (le_eight H s) ha hb (fun q => by rw [q, ha] at hb; norm_num at hb) e

theorem cliqueNum : CliqueNumW c0 (((37875 : ℤ) : ℝ) / (65536 * ((1 : ℤ) : ℝ))) (((327 : ℤ) : ℝ) / ((1000 : ℤ) : ℝ)) (((3051223 : ℤ) : ℝ) / (65536 * ((1000 : ℤ) : ℝ))) := by
  constructor <;> norm_num [c0]
theorem cliqueTiles : CliqueTiles c0 (((37875 : ℤ) : ℝ) / (65536 * ((1 : ℤ) : ℝ))) (((327 : ℤ) : ℝ) / ((1000 : ℤ) : ℝ)) (((3051223 : ℤ) : ℝ) / (65536 * ((1000 : ℤ) : ℝ))) := by
  have h := geo_ok
  simp only [geo, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, Holds] at h
  exact CliqueTiles.of (by norm_num) (by norm_num) (by norm_num) (by norm_num) h.1 h.2.1 h.2.2

/-- **3-cycles of edges are tiles** if all degrees are at least 4 -/
theorem clique (H : IsHull T c0 Y R g) (s : Sep c0 Y) (d4 : ∀ v, 4 ≤ (T.nbr v).card) : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x :=
  H.cliqueW s d4 cliqueTiles cliqueNum
/-- **3-cycles of edges are tiles**, except the three neighbours of a vertex of degree 3 -/
theorem clique3 (H : IsHull T c0 Y R g) (s : Sep c0 Y) {a : Fin 19} (ha : (T.nbr a).card = 3) : ∀ x u y, T.edge x u → T.edge u y → T.edge y x →
    T.Tri x u y ∨ T.Tri y u x ∨ (T.edge a x ∧ T.edge a u ∧ T.edge a y) :=
  H.clique3 s (fun v hv => by
    have := H.sphere.toRegular.degree v
    have : (T.nbr v).card ≠ 3 := fun h => hv (one_three H s h ha)
    omega) (fun _ e => five_le H s ha e) cliqueTiles cliqueNum

/-- The degrees: all between 4 and 7; or one 8 and the others between 4 and 7; or one 3, its neighbours between 5 and 7 and the others between 4 and 7. -/
theorem degrees (H : IsHull T c0 Y R g) (s : Sep c0 Y) : (∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) ∨
    (∃ a, (T.nbr a).card = 8 ∧ ∀ v, v ≠ a → 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) ∨
    ∃ a, (T.nbr a).card = 3 ∧ (∀ v, T.edge a v → 5 ≤ (T.nbr v).card) ∧ ∀ v, v ≠ a → 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7 := by
  have lo v := H.sphere.toRegular.degree v
  have hi := le_eight H s
  by_cases h : ∃ a, (T.nbr a).card = 3
  · obtain ⟨a, ha⟩ := h
    refine Or.inr (Or.inr ⟨a, ha, fun v e => five_le H s ha e, fun v hv => ⟨?_, no_eight H s ha v⟩⟩)
    have : (T.nbr v).card ≠ 3 := fun h => hv (one_three H s h ha)
    have := lo v
    omega
  have lo4 v : 4 ≤ (T.nbr v).card := by
    have : (T.nbr v).card ≠ 3 := fun e => h ⟨v, e⟩
    have := lo v
    omega
  by_cases k : ∃ a, (T.nbr a).card = 8
  · obtain ⟨a, ha⟩ := k
    refine Or.inr (Or.inl ⟨a, ha, fun v hv => ⟨lo4 v, ?_⟩⟩)
    have : (T.nbr v).card ≠ 8 := fun h => hv (one_eight H s h ha)
    have := hi v
    omega
  · refine Or.inl fun v => ⟨lo4 v, ?_⟩
    have : (T.nbr v).card ≠ 8 := fun e => k ⟨v, e⟩
    have := hi v
    omega

end N19
