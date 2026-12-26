import Tammes.MainCase
import Tammes.GeoMain
import N18.Ref
import N18.More

/-! # 18 points: the main theorem from the open statements

`Rest18`: what is still open. Proved already: no 19 points, degrees from 4 to 7, no separating triangles (N18/More.lean), existence of the reference (N18/Ref.lean). -/

namespace N18
open Tammes Hull27
open scoped RealInnerProductSpace

/-- the 32 faces of the hull of the reference, positively oriented. -/
def faces : List (Triple 18) := [(0, 5, 14), (0, 8, 5), (0, 13, 15), (0, 14, 16), (0, 15, 8), (0, 16, 13), (1, 9, 11), (1, 10, 9), (1, 11, 12), (1, 12, 17), (1, 17, 10), (2, 3, 5),
  (2, 4, 11), (2, 5, 8), (2, 6, 4), (2, 8, 6), (2, 11, 3), (3, 9, 14), (3, 11, 9), (3, 14, 5), (4, 6, 12), (4, 12, 11), (6, 7, 12), (6, 8, 15),
  (6, 15, 7), (7, 13, 17), (7, 15, 13), (7, 17, 12), (9, 10, 14), (10, 13, 16), (10, 16, 14), (10, 17, 13)]

/-- its 48 edges -/
def edges : List (Fin 18 × Fin 18) := [(0, 5), (0, 8), (0, 13), (0, 14), (0, 15), (0, 16), (1, 9), (1, 10), (1, 11), (1, 12), (1, 17), (2, 3), (2, 4), (2, 5), (2, 6), (2, 8), (2, 11), (3, 5),
  (3, 9), (3, 11), (3, 14), (4, 6), (4, 11), (4, 12), (5, 8), (5, 14), (6, 7), (6, 8), (6, 12), (6, 15), (7, 12), (7, 13), (7, 15), (7, 17), (8, 15), (9, 10),
  (9, 11), (9, 14), (10, 13), (10, 14), (10, 16), (10, 17), (11, 12), (12, 17), (13, 15), (13, 16), (13, 17), (14, 16)]

/-- the inner products of the rounded table -/
noncomputable def prod (i j : Fin 18) : ℝ := (RefK.tp table i j : ℝ) / 10 ^ 24

theorem c_le_c0 {c : ℝ} (h : c ≤ 648695832223217 / 10 ^ 15) : c ≤ c0 := h.trans (by unfold c0; norm_num)

theorem degrees {T : Atlas 18} {Y : Fin 18 → V} {R g : Fin 18 → Fin 18 → ℝ} (H : IsHull T c0 Y R g) (s : Sep c0 Y) (v : Fin 18) :
    4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7 := ⟨four_le H s v, le_seven H s v⟩

/-- The open statements. `left`: the triangulations that the search leaves besides `faces`; `del`: size of the neighbourhood, in inner products of `edges`. -/
structure Rest18 (left : List (List (Triple 18))) (del : ℝ) : Prop where
  /-- C: the search -/
  search : SSearchD c0 4 7 (faces :: left)
  /-- F: certificates of the triangulations that are left -/
  out : ∀ l ∈ left, SOut c0 l
  /-- F: from the triangulation of the reference to its neighbourhood -/
  near : ∀ c : ℝ, c ≤ 648695832223217 / 10 ^ 15 → SNear c0 c edges faces prod del
  /-- D: local uniqueness -/
  unique : ∀ (c : ℝ) (X : Fin 18 → V), IsX c X → SUnique c X edges faces prod del

/-- **The main theorem from the open statements.** -/
theorem Rest18.tammes18 {left : List (List (Triple 18))} {del : ℝ} (H : Rest18 left del) : Tammes18 := by
  refine tammes18_of_unique fun c X h Y hY => ?_
  have hi : c ≤ 648695832223217 / 10 ^ 15 := by exact_mod_cast h.hi
  have o : OpenCase c0 c edges faces [prod] del 4 7 left (fun Y => Congruent Y X) :=
    ⟨none19, exists_hull.hull c0_nonneg c0_lt_one, fun _ _ _ _ s h => degrees h s, fun _ _ _ _ s h => clique h s, H.search, H.out, (H.near c hi).nears,
      fun p hp Y s n => by
        obtain rfl := List.mem_singleton.mp hp
        exact H.unique c X h Y s n, fun _ _ h => h.of_comp⟩
  exact o.end (c_le_c0 hi) hY

end N18
#print axioms N18.Rest18.tammes18
