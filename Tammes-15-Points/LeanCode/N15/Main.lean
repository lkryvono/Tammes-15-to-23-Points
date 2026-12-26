import Tammes.MainCase
import Tammes.GeoMain
import N15.Ref
import N15.None

/-! # 15 points: the main theorem from the open statements

`Rest15`: what is still open. Proved already: no 16 points (from the theorem for 16 points), degrees from 4 to 7, no separating triangles (N15/More.lean), existence of the reference (N15/Ref.lean). -/

namespace N15
open Tammes Hull27
open scoped RealInnerProductSpace

/-- the 26 faces of the hull of the reference, positively oriented. Both optimal configurations have this triangulation, with the same numbering. -/
def faces : List (Triple 15) := [(0, 1, 4), (0, 3, 1), (0, 4, 6), (0, 6, 14), (0, 14, 3), (1, 3, 5), (1, 5, 8), (1, 8, 4), (2, 7, 8), (2, 8, 9), (2, 9, 11), (2, 11, 12),
  (2, 12, 7), (3, 10, 13), (3, 13, 5), (3, 14, 10), (4, 7, 6), (4, 8, 7), (5, 9, 8), (5, 13, 9), (6, 7, 12), (6, 12, 14), (9, 13, 11), (10, 11, 13),
  (10, 12, 11), (10, 14, 12)]

/-- its 39 edges -/
def edges : List (Fin 15 × Fin 15) := [(0, 1), (0, 3), (0, 4), (0, 6), (0, 14), (1, 3), (1, 4), (1, 5), (1, 8), (2, 7), (2, 8), (2, 9), (2, 11), (2, 12), (3, 5), (3, 10), (3, 13), (3, 14),
  (4, 6), (4, 7), (4, 8), (5, 8), (5, 9), (5, 13), (6, 7), (6, 12), (6, 14), (7, 8), (7, 12), (8, 9), (9, 11), (9, 13), (10, 11), (10, 12), (10, 13), (10, 14),
  (11, 12), (11, 13), (12, 14)]

/-- the numbers of the rows of the table for the two configurations -/
def t1 (i : Fin 15) : Fin 18 := Fin.castLE (by decide) i
def t2 (i : Fin 15) : Fin 18 := if i = 3 then 15 else Fin.castLE (by decide) i

/-- the inner products of the rounded table, first configuration -/
noncomputable def prod1 (i j : Fin 15) : ℝ := (RefK.tp table (t1 i) (t1 j) : ℝ) / 10 ^ 24
/-- the inner products of the rounded table, second configuration -/
noncomputable def prod2 (i j : Fin 15) : ℝ := (RefK.tp table (t2 i) (t2 j) : ℝ) / 10 ^ 24

theorem c_le_c0 {c : ℝ} (h : c ≤ 592605902925104 / 10 ^ 15) : c ≤ c0 := h.trans (by unfold c0; norm_num)

theorem degrees {T : Atlas 15} {Y : Fin 15 → V} {R g : Fin 15 → Fin 15 → ℝ} (H : IsHull T c0 Y R g) (s : Sep c0 Y) (v : Fin 15) :
    4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7 := ⟨four_le H s v, le_seven H s v⟩

/-- The open statements. `left`: the triangulations that the search leaves besides `faces`; `del`: size of the neighbourhood, in inner products of `edges`. -/
structure Rest15 (left : List (List (Triple 15))) (del : ℝ) : Prop where
  /-- C: the search -/
  search : SSearchD c0 4 7 (faces :: left)
  /-- F: certificates of the triangulations that are left -/
  out : ∀ l ∈ left, SOut c0 l
  /-- F: from the triangulation of the reference to its neighbourhood -/
  near : ∀ c : ℝ, c ≤ 592605902925104 / 10 ^ 15 → SNears c0 c edges faces [prod1, prod2] del
  /-- D: local uniqueness of both configurations -/
  unique1 : ∀ (c : ℝ) (x : Fin 18 → V), IsX c x → SUnique c (first x) edges faces prod1 del
  unique2 : ∀ (c : ℝ) (x : Fin 18 → V), IsX c x → SUnique c (second x) edges faces prod2 del

/-- **The main theorem from the open statements.** -/
theorem Rest15.tammes15 {left : List (List (Triple 15))} {del : ℝ} (H : Rest15 left del) (h16 : N16.Tammes16) : Tammes15 := by
  refine tammes15_of_unique fun c x h Y hY => ?_
  have hi : c ≤ 592605902925104 / 10 ^ 15 := by exact_mod_cast h.hi
  have o : OpenCase c0 c edges faces [prod1, prod2] del 4 7 left (fun Y => Congruent Y (first x) ∨ Congruent Y (second x)) :=
    ⟨none16 h16, exists_hull.hull c0_nonneg c0_lt_one, fun _ _ _ _ s h => degrees h s, fun _ _ _ _ s h => clique h s, H.search, H.out, H.near c hi,
      fun p hp Y s n => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact Or.inl (H.unique1 c x h Y s n)
        · exact Or.inr (H.unique2 c x h Y s n),
      fun _ _ h => h.imp Congruent.of_comp Congruent.of_comp⟩
  exact o.end (c_le_c0 hi) hY

end N15
#print axioms N15.Rest15.tammes15
