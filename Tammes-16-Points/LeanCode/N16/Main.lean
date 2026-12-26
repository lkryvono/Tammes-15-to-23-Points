import Tammes.MainCase
import Tammes.GeoMain
import N16.Ref
import N16.More

/-! # 16 points: the main theorem from the open statements

`Rest16`: what is still open. Proved already: no 17 points, degrees from 4 to 7, no separating triangles (N16/More.lean), existence of the reference (N16/Ref.lean). -/

namespace N16
open Tammes Hull27
open scoped RealInnerProductSpace

/-- the 28 faces of the hull of the reference, positively oriented. The hull has two square facets; its four triangulations are the same triangulation up to the numbering,
and also the inner products on the edges agree (the symmetries of the reference act transitively on them), so one of them is enough. -/
def faces : List (Triple 16) := [(0, 1, 12), (0, 4, 10), (0, 10, 1), (0, 12, 15), (0, 14, 4), (0, 15, 14), (1, 9, 12), (1, 10, 11), (1, 11, 9), (2, 4, 14), (2, 5, 4), (2, 6, 5),
  (2, 8, 6), (2, 14, 8), (3, 6, 8), (3, 7, 9), (3, 8, 13), (3, 9, 11), (3, 11, 6), (3, 13, 7), (4, 5, 10), (5, 6, 11), (5, 11, 10), (7, 12, 9),
  (7, 13, 15), (7, 15, 12), (8, 14, 13), (13, 14, 15)]

/-- its 42 edges -/
def edges : List (Fin 16 × Fin 16) := [(0, 1), (0, 4), (0, 10), (0, 12), (0, 14), (0, 15), (1, 9), (1, 10), (1, 11), (1, 12), (2, 4), (2, 5), (2, 6), (2, 8), (2, 14), (3, 6), (3, 7), (3, 8),
  (3, 9), (3, 11), (3, 13), (4, 5), (4, 10), (4, 14), (5, 6), (5, 10), (5, 11), (6, 8), (6, 11), (7, 9), (7, 12), (7, 13), (7, 15), (8, 13), (8, 14), (9, 11),
  (9, 12), (10, 11), (12, 15), (13, 14), (13, 15), (14, 15)]

/-- the inner products of the rounded table -/
noncomputable def prod (i j : Fin 16) : ℝ := (RefK.tp table i j : ℝ) / 10 ^ 24

theorem c_le_c0 {c : ℝ} (h : c ≤ 612294616482727 / 10 ^ 15) : c ≤ c0 := h.trans (by unfold c0; norm_num)

theorem degrees {T : Atlas 16} {Y : Fin 16 → V} {R g : Fin 16 → Fin 16 → ℝ} (H : IsHull T c0 Y R g) (s : Sep c0 Y) (v : Fin 16) :
    4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7 := ⟨four_le H s v, le_seven H s v⟩

/-- The open statements. `left`: the triangulations that the search leaves besides `faces`; `del`: size of the neighbourhood, in inner products of `edges`. -/
structure Rest16 (left : List (List (Triple 16))) (del : ℝ) : Prop where
  /-- C: the search -/
  search : SSearchD c0 4 7 (faces :: left)
  /-- F: certificates of the triangulations that are left -/
  out : ∀ l ∈ left, SOut c0 l
  /-- F: from the triangulation of the reference to its neighbourhood -/
  near : ∀ c : ℝ, c ≤ 612294616482727 / 10 ^ 15 → SNear c0 c edges faces prod del
  /-- D: local uniqueness -/
  unique : ∀ (c : ℝ) (X : Fin 16 → V), IsX c X → SUnique c X edges faces prod del

/-- **The main theorem from the open statements.** -/
theorem Rest16.tammes16 {left : List (List (Triple 16))} {del : ℝ} (H : Rest16 left del) : Tammes16 := by
  refine tammes16_of_unique fun c X h Y hY => ?_
  have hi : c ≤ 612294616482727 / 10 ^ 15 := by exact_mod_cast h.hi
  have o : OpenCase c0 c edges faces [prod] del 4 7 left (fun Y => Congruent Y X) :=
    ⟨none17, exists_hull.hull c0_nonneg c0_lt_one, fun _ _ _ _ s h => degrees h s, fun _ _ _ _ s h => clique h s, H.search, H.out, (H.near c hi).nears,
      fun p hp Y s n => by
        obtain rfl := List.mem_singleton.mp hp
        exact H.unique c X h Y s n, fun _ _ h => h.of_comp⟩
  exact o.end (c_le_c0 hi) hY

end N16
#print axioms N16.Rest16.tammes16
