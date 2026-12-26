import Tammes.MainCase
import Tammes.GeoMain
import N20.Ref
import N20.More

/-! # 20 points: the main theorem from the open statements

`Rest20`: what is still open. Proved already: no 21 points, degrees from 4 to 7, no separating triangles (N20/More.lean), existence of the reference (N20/Ref.lean). -/

namespace N20
open Tammes Hull27
open scoped RealInnerProductSpace

/-- the 36 faces of the hull of the reference, positively oriented. The points number 5 and 12 are free. -/
def faces : List (Triple 20) := [(0, 8, 16), (0, 11, 17), (0, 16, 19), (0, 17, 8), (0, 19, 11), (1, 2, 5), (1, 5, 6), (1, 6, 9), (1, 7, 2), (1, 9, 10), (1, 10, 7), (2, 3, 11),
  (2, 7, 3), (2, 11, 5), (3, 7, 14), (3, 14, 17), (3, 17, 11), (4, 9, 18), (4, 10, 9), (4, 12, 10), (4, 13, 12), (4, 18, 13), (5, 11, 19), (5, 15, 6),
  (5, 19, 15), (6, 15, 18), (6, 18, 9), (7, 10, 14), (8, 12, 13), (8, 13, 16), (8, 17, 12), (10, 12, 14), (12, 17, 14), (13, 15, 16), (13, 18, 15), (15, 19, 16)]

/-- the 42 edges of the hull between points of the core (12 more edges contain one of the free points) -/
def edges : List (Fin 20 × Fin 20) := [(0, 8), (0, 11), (0, 16), (0, 17), (0, 19), (1, 2), (1, 6), (1, 7), (1, 9), (1, 10), (2, 3), (2, 7), (2, 11), (3, 7), (3, 11), (3, 14), (3, 17), (4, 9),
  (4, 10), (4, 13), (4, 18), (6, 9), (6, 15), (6, 18), (7, 10), (7, 14), (8, 13), (8, 16), (8, 17), (9, 10), (9, 18), (10, 14), (11, 17), (11, 19), (13, 15), (13, 16),
  (13, 18), (14, 17), (15, 16), (15, 18), (15, 19), (16, 19)]

/-- the inner products of the rounded table -/
noncomputable def prod (i j : Fin 20) : ℝ := (RefK.tp table i j : ℝ) / 10 ^ 24

theorem c_le_c0 {c : ℝ} (h : c ≤ 676477138129742 / 10 ^ 15) : c ≤ c0 := h.trans (by unfold c0; norm_num)

theorem degrees {T : Atlas 20} {Y : Fin 20 → V} {R g : Fin 20 → Fin 20 → ℝ} (H : IsHull T c0 Y R g) (s : Sep c0 Y) (v : Fin 20) :
    4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7 := ⟨four_le H s v, le_seven H s v⟩

/-- The open statements. `left`: the triangulations that the search leaves besides `faces`; `del`: size of the neighbourhood, in inner products of `edges`. -/
structure Rest20 (left : List (List (Triple 20))) (del : ℝ) : Prop where
  /-- C: the search -/
  search : SSearchD c0 4 7 (faces :: left)
  /-- F: certificates of the triangulations that are left -/
  out : ∀ l ∈ left, SOut c0 l
  /-- F: from the triangulation of the reference to its neighbourhood -/
  near : ∀ c : ℝ, c ≤ 676477138129742 / 10 ^ 15 → SNear c0 c edges faces prod del
  /-- D: local uniqueness of the core -/
  unique : ∀ (c : ℝ) (X : Fin 20 → V), IsX c X → ∀ Y : Fin 20 → V, Sep c Y → Near edges faces prod del Y →
    ∃ R : V ≃ₗᵢ[ℝ] V, ∀ i, i ≠ 5 → i ≠ 12 → R (Y i) = X i

/-- **The main theorem from the open statements.** -/
theorem Rest20.tammes20 {left : List (List (Triple 20))} {del : ℝ} (H : Rest20 left del) : Tammes20 := by
  refine tammes20_of_unique fun c X h Y hY => ?_
  have hi : c ≤ 676477138129742 / 10 ^ 15 := by exact_mod_cast h.hi
  have o : OpenCase c0 c edges faces [prod] del 4 7 left (fun Y => ∃ (R : V ≃ₗᵢ[ℝ] V) (σ : Equiv.Perm (Fin 20)), ∀ i, i ≠ 5 → i ≠ 12 → R (Y (σ i)) = X i) :=
    ⟨none21, exists_hull.hull c0_nonneg c0_lt_one, fun _ _ _ _ s h => degrees h s, fun _ _ _ _ s h => clique h s, H.search, H.out, (H.near c hi).nears,
      fun p hp Y s n => by
        obtain rfl := List.mem_singleton.mp hp
        obtain ⟨R, e⟩ := H.unique c X h Y s n
        exact ⟨R, 1, e⟩, fun Y τ ⟨R, σ, e⟩ => ⟨R, σ.trans τ, e⟩⟩
  exact o.end (c_le_c0 hi) hY

end N20
#print axioms N20.Rest20.tammes20
