import Tammes.Main
import N17.Statement

/-! # 17 points: the main theorem from the open statements

One field of `Open17` for each part of the proof. `tammes17_of`: they imply `N17.Tammes17`. -/

namespace N17
open Tammes Hull27
open scoped RealInnerProductSpace

/-- `cos d0`, a rational number slightly above the interval of `c`: `d0` is .0004 degrees smaller than the optimal distance. -/
noncomputable def c0 : ℝ := 6281 / 10000

/-- the 30 faces of the hull of the reference, positively oriented -/
def faces : List (Triple 17) := [(0, 2, 15), (0, 3, 14), (0, 7, 2), (0, 14, 7), (0, 15, 3), (1, 6, 11), (1, 8, 10), (1, 10, 16), (1, 11, 8), (1, 16, 6),
  (2, 7, 8), (2, 8, 11), (2, 11, 15), (3, 4, 14), (3, 5, 12), (3, 12, 4), (3, 15, 5), (4, 9, 14), (4, 12, 13), (4, 13, 9), (5, 6, 12), (5, 15, 6), (6, 15, 11),
  (6, 16, 12), (7, 9, 10), (7, 10, 8), (7, 14, 9), (9, 13, 10), (10, 13, 16), (12, 16, 13)]

/-- its 45 edges; 34 of them are the contacts, the others are 0-7, 1-6, 2-15, 3-12, 3-14, 3-15, 6-12, 6-15, 7-10, 10-16, 12-13 -/
def edges : List (Fin 17 × Fin 17) := [(0, 2), (0, 3), (0, 7), (0, 14), (0, 15), (1, 6), (1, 8), (1, 10), (1, 11), (1, 16), (2, 7), (2, 8), (2, 11), (2, 15),
  (3, 4), (3, 5), (3, 12), (3, 14), (3, 15), (4, 9), (4, 12), (4, 13), (4, 14), (5, 6), (5, 12), (5, 15), (6, 11), (6, 12), (6, 15), (6, 16), (7, 8), (7, 9),
  (7, 10), (7, 14), (8, 10), (8, 11), (9, 10), (9, 13), (9, 14), (10, 13), (10, 16), (11, 15), (12, 13), (12, 16), (13, 16)]

/-- the inner products of the rounded table -/
noncomputable def prod (i j : Fin 17) : ℝ := ((table i 0 * table j 0 + table i 1 * table j 1 + table i 2 * table j 2 : ℤ) : ℝ) / 10 ^ 24

/-- the reference configuration: everything in `Tammes17` except the uniqueness -/
structure Ref (c : ℝ) (X : Fin 17 → V) : Prop where
  lo : (628094415069992 / 10 ^ 15 : ℝ) ≤ c
  hi : c ≤ (628094415070052 / 10 ^ 15 : ℝ)
  sep : Sep c X
  tab : ∀ i m, |X i m - (table i m : ℝ) / 10 ^ 12| < 1 / 10 ^ 11
  con : {p : Fin 17 × Fin 17 | p.1 < p.2 ∧ ⟪X p.1, X p.2⟫ = c}.ncard = 34

/-- The open statements. `left`: the triangulations that the search leaves besides `faces`; `del`: size of the neighbourhood, in inner products of the 45 edges. -/
structure Open17 (left : List (List (Triple 17))) (del : ℝ) : Prop where
  /-- E: `T(18) < d0` -/
  none : SNone 18 c0
  /-- A: the hull triangulation -/
  hull : HullExists 17
  /-- C: the search -/
  search : SSearch c0 (faces :: left)
  /-- F: certificates of the triangulations that are left -/
  out : ∀ l ∈ left, SOut c0 l
  /-- F: from the triangulation of the reference to its neighbourhood; the hypothesis about `c` is all that is known at this place -/
  near : ∀ c : ℝ, c ≤ 628094415070052 / 10 ^ 15 → SNear c0 c edges faces prod del
  /-- D: existence and local uniqueness -/
  ends : ∃ (c : ℝ) (X : Fin 17 → V), Ref c X ∧ SUnique c X edges faces prod del

theorem c_le_c0 {c : ℝ} (h : c ≤ (628094415070052 / 10 ^ 15 : ℝ)) : c ≤ c0 := h.trans (by unfold c0; norm_num)

/-- **The main theorem from the open statements.** -/
theorem tammes17_of {left : List (List (Triple 17))} {del : ℝ} (H : Open17 left del) : Tammes17 := by
  obtain ⟨c, X, r, u⟩ := H.ends
  refine ⟨c, X, r.lo, r.hi, r.sep, r.tab, r.con, fun Y hY => ?_⟩
  have o : Open c0 c X edges faces prod del left := ⟨H.none, H.hull.hull (by unfold c0; norm_num) (by unfold c0; norm_num), H.search, H.out, H.near c r.hi, u⟩
  exact o.congruent (c_le_c0 r.hi) hY

end N17
