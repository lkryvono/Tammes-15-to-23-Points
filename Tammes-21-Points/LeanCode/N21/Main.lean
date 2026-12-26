import Tammes.MainCases
import Tammes.GeoMain
import N21.Ref
import N21.GenRef
import N21.More

/-! # 21 points: the main theorem from the open statements

`Rest21`: what has to be proved. The existence of the reference is in N21/Ref.lean. -/

namespace N21
open Tammes Hull27
open scoped RealInnerProductSpace

/-- its 57 edges -/
def edges : List (Fin 21 × Fin 21) := [(0, 3), (0, 4), (0, 7), (0, 14), (0, 15), (1, 5), (1, 8), (1, 9), (1, 17), (1, 20), (2, 9), (2, 11), (2, 12), (2, 16), (2, 19), (2, 20), (3, 4), (3, 5),
  (3, 15), (3, 17), (4, 6), (4, 7), (4, 10), (4, 17), (5, 8), (5, 15), (5, 17), (6, 9), (6, 10), (6, 12), (6, 17), (7, 10), (7, 14), (7, 18), (8, 11), (8, 13),
  (8, 15), (8, 20), (9, 12), (9, 17), (9, 20), (10, 12), (10, 16), (10, 18), (11, 13), (11, 19), (11, 20), (12, 16), (13, 14), (13, 15), (13, 19), (14, 15), (14, 18), (14, 19),
  (16, 18), (16, 19), (18, 19)]

/-- the inner products of the rounded table -/
noncomputable def prod (i j : Fin 21) : ℝ := (RefK.tp table i j : ℝ) / 10 ^ 24

theorem c_le_c0 {c : ℝ} (h : c ≤ 699498431066477 / 10 ^ 15) : c ≤ c0 := h.trans (by unfold c0; norm_num)

/-- The open statements. `left`: the triangulations that the search leaves besides `faces`; `del`: size of the neighbourhood, in inner products of `edges`. -/
structure Rest21 (left : List (List (Triple 21))) (del : ℝ) : Prop where
  /-- no 22 points -/
  none : SNone 22 c0
  /-- C: the search -/
  search : SSearch c0 (faces :: left)
  /-- F: certificates of the triangulations that are left -/
  out : ∀ l ∈ left, SOut c0 l
  /-- F: from the triangulation of the reference to its neighbourhood -/
  near : ∀ c : ℝ, c ≤ 699498431066477 / 10 ^ 15 → SNear c0 c edges faces prod del
  /-- D: local uniqueness -/
  unique : ∀ (c : ℝ) (X : Fin 21 → V), IsX c X → SUnique c X edges faces prod del

/-- **The main theorem from the open statements.** -/
theorem Rest21.tammes21 {left : List (List (Triple 21))} {del : ℝ} (H : Rest21 left del) : Tammes21 := by
  refine tammes21_of_unique fun c X h Y hY => ?_
  have hi : c ≤ 699498431066477 / 10 ^ 15 := by exact_mod_cast h.hi
  refine end_of_cases (G := fun Y => Congruent Y X) H.none (exists_hull.hull c0_nonneg c0_lt_one) H.search (fun M hM => ?_) (c_le_c0 hi) hY
  rcases List.mem_cons.mp hM with rfl | hM
  · exact (H.near c hi).nears.toEnd (fun p hp Y s n => by
        obtain rfl := List.mem_singleton.mp hp
        exact H.unique c X h Y s n) fun _ _ h => h.of_comp
  · exact (H.out M hM).toEnd (c_le_c0 hi)

end N21
#print axioms N21.Rest21.tammes21
