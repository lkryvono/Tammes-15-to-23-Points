import Tammes.MainCases
import Tammes.GeoMain
import N22.Ref
import N22.GenRef
import N22.More

/-! # 22 points: the main theorem from the open statements

`Rest22`: what has to be proved. The existence of the reference is in N22/Ref.lean. -/

namespace N22
open Tammes Hull27
open scoped RealInnerProductSpace

/-- its 60 edges -/
def edges : List (Fin 22 × Fin 22) := [(0, 4), (0, 10), (0, 17), (0, 18), (0, 19), (0, 20), (1, 6), (1, 14), (1, 17), (1, 18), (1, 21), (2, 6), (2, 7), (2, 9), (2, 11), (2, 21), (3, 6), (3, 7),
  (3, 8), (3, 17), (3, 20), (4, 10), (4, 13), (4, 15), (4, 19), (5, 9), (5, 10), (5, 12), (5, 13), (5, 14), (5, 21), (6, 7), (6, 17), (6, 21), (7, 8), (7, 11),
  (7, 16), (8, 16), (8, 19), (8, 20), (9, 11), (9, 12), (9, 21), (10, 13), (10, 14), (10, 18), (11, 12), (11, 16), (12, 13), (12, 15), (12, 16), (13, 15), (14, 18), (14, 21),
  (15, 16), (15, 19), (16, 19), (17, 18), (17, 20), (19, 20)]

/-- the inner products of the rounded table -/
noncomputable def prod (i j : Fin 22) : ℝ := (RefK.tp table i j : ℝ) / 10 ^ 24

theorem c_le_c0 {c : ℝ} (h : c ≤ 710306258579791 / 10 ^ 15) : c ≤ c0 := h.trans (by unfold c0; norm_num)

/-- The open statements. `left`: the triangulations that the search leaves besides `faces`; `del`: size of the neighbourhood, in inner products of `edges`. -/
structure Rest22 (left : List (List (Triple 22))) (del : ℝ) : Prop where
  /-- no 23 points -/
  none : SNone 23 c0
  /-- C: the search -/
  search : SSearch c0 (faces :: left)
  /-- F: certificates of the triangulations that are left -/
  out : ∀ l ∈ left, SOut c0 l
  /-- F: from the triangulation of the reference to its neighbourhood -/
  near : ∀ c : ℝ, c ≤ 710306258579791 / 10 ^ 15 → SNear c0 c edges faces prod del
  /-- D: local uniqueness -/
  unique : ∀ (c : ℝ) (X : Fin 22 → V), IsX c X → SUnique c X edges faces prod del

/-- **The main theorem from the open statements.** -/
theorem Rest22.tammes22 {left : List (List (Triple 22))} {del : ℝ} (H : Rest22 left del) : Tammes22 := by
  refine tammes22_of_unique fun c X h Y hY => ?_
  have hi : c ≤ 710306258579791 / 10 ^ 15 := by exact_mod_cast h.hi
  refine end_of_cases (G := fun Y => Congruent Y X) H.none (exists_hull.hull c0_nonneg c0_lt_one) H.search (fun M hM => ?_) (c_le_c0 hi) hY
  rcases List.mem_cons.mp hM with rfl | hM
  · exact (H.near c hi).nears.toEnd (fun p hp Y s n => by
        obtain rfl := List.mem_singleton.mp hp
        exact H.unique c X h Y s n) fun _ _ h => h.of_comp
  · exact (H.out M hM).toEnd (c_le_c0 hi)

end N22
#print axioms N22.Rest22.tammes22
