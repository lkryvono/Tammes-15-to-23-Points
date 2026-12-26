import Tammes.MainCases
import Tammes.GeoMain
import N23.Ref
import N23.GenRef
import N23.More

/-! # 23 points: the main theorem from the open statements

`Rest23`: what has to be proved. The existence of the reference is in N23/Ref.lean. -/

namespace N23
open Tammes Hull27
open scoped RealInnerProductSpace

/-- the 57 edges of the hull between points of the core (6 more edges contain the free point) -/
def edges : List (Fin 23 × Fin 23) := [(0, 7), (0, 11), (0, 13), (0, 18), (0, 19), (1, 2), (1, 9), (1, 14), (1, 15), (1, 17), (1, 21), (2, 7), (2, 9), (2, 13), (2, 14), (3, 4), (3, 6), (3, 10),
  (3, 17), (3, 18), (4, 8), (4, 15), (4, 17), (5, 10), (5, 11), (5, 12), (5, 22), (6, 7), (6, 14), (6, 17), (6, 18), (7, 13), (7, 14), (7, 18), (8, 12), (8, 15),
  (8, 16), (8, 21), (9, 13), (9, 16), (9, 21), (10, 11), (10, 18), (11, 18), (11, 19), (11, 22), (12, 16), (12, 22), (13, 16), (13, 19), (13, 22), (14, 17), (15, 17), (15, 21),
  (16, 21), (16, 22), (19, 22)]

/-- the inner products of the rounded table -/
noncomputable def prod (i j : Fin 23) : ℝ := (RefK.tp table i j : ℝ) / 10 ^ 24

theorem c_le_c0 {c : ℝ} (h : c ≤ 722846984868500 / 10 ^ 15) : c ≤ c0 := h.trans (by unfold c0; norm_num)

/-- `Y` agrees with `X` on the core, after an isometry and a numbering -/
def Core (X Y : Fin 23 → V) : Prop := ∃ (R : V ≃ₗᵢ[ℝ] V) (σ : Equiv.Perm (Fin 23)), ∀ i, i ≠ 20 → R (Y (σ i)) = X i

/-- The open statements. `refs`: the triangulations that belong to the reference (`faces` and those with other diagonals), `left`: the other
triangulations that the search leaves. -/
structure Rest23 (refs left : List (List (Triple 23))) : Prop where
  /-- no 24 points -/
  none : SNone 24 c0
  /-- C: the search -/
  search : SSearch c0 (refs ++ left)
  /-- F: certificates of the triangulations that are left -/
  out : ∀ l ∈ left, SOut c0 l
  /-- D, F: each triangulation of the reference leads to the core of the reference. `Tammes.SNears.toEnd`: from a neighbourhood and local uniqueness. -/
  near : ∀ (c : ℝ) (X : Fin 23 → V), IsX c X → ∀ M ∈ refs, SEnd c0 c M (Core X)

/-- **The main theorem from the open statements.** -/
theorem Rest23.tammes23 {refs left : List (List (Triple 23))} (H : Rest23 refs left) : Tammes23 := by
  refine tammes23_of_unique fun c X h Y hY => ?_
  have hi : c ≤ 722846984868500 / 10 ^ 15 := by exact_mod_cast h.hi
  refine end_of_cases (G := Core X) H.none (exists_hull.hull c0_nonneg c0_lt_one) H.search (fun M hM => ?_) (c_le_c0 hi) hY
  rcases List.mem_append.mp hM with hM | hM
  · exact H.near c X h M hM
  · exact (H.out M hM).toEnd (c_le_c0 hi)

end N23
#print axioms N23.Rest23.tammes23
