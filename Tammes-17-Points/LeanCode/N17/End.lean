import N17.Rows
import N17.Angles
import N17.GenMaps
import N17.Loc
import N17.GenSearch
import N17.COut

/-! # The end of the proof

`tammes17` is the theorem. `Rest17` contains the two statements of part F (`out`, `near` in `N17/COut.lean`). The other parts: no 18 points (`none18`), all degrees between 4 and 7 (`degrees`),
every 3-cycle of edges is a tile (`clique`), the search (`search17`, part C, with the prices `prices17`), existence and local uniqueness (`ends`, part D with part A). -/

namespace N17
open Tammes Hull27

/-- **`T(18) < d₀`**: there are no 18 points with inner products at most `c0`. -/
theorem none18 : SNone 18 c0 := tiles17.none

variable {T : Atlas 17} {Y : Fin 17 → V} {R g : Fin 17 → Fin 17 → ℝ}
theorem degrees (H : IsHull T c0 Y R g) (s : Sep c0 Y) (v : Fin 17) : 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7 := ⟨tiles17.four_le H s v, tiles17.le_seven H s v⟩
theorem clique (H : IsHull T c0 Y R g) (s : Sep c0 Y) : Clique T := tiles17.clique H s

structure Rest17 : Prop where
  /-- F: certificates of the 479 triangulations that are left -/
  out : ∀ l ∈ left, SOut c0 l
  /-- F: from the triangulation of the reference to its neighbourhood -/
  near : ∀ c : ℝ, c ≤ 628094415070052 / 10 ^ 15 → SNear c0 c edges faces prod (1 / 50)

theorem Rest17.tammes17 (H : Rest17) : Tammes17 :=
  tammes17_of ⟨none18, exists_hull, (search17 prices17).search (fun _ _ _ _ s h v => degrees h s v) (fun _ _ _ _ s h => clique h s), H.out, H.near, ends⟩

/-- **The Tammes problem for 17 points** -/
theorem tammes17 : Tammes17 := Rest17.tammes17 ⟨out, near⟩

end N17
