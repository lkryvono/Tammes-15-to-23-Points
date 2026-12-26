import N22.GenMaps
import N22.Search
import N22.Loc
import N22.More

/-! # 22 points: the last step

`Ends L`: every configuration at least as good as the reference `X` whose triangulation is in the list `L` is the reference (up to an isometry and the numbering). Two ways to prove it:
`Ends.of_out` (the triangulation is impossible for the cutoff `c0`) and a neighbourhood of the reference with local uniqueness (`faces_end`); some triangulations are impossible only
for `c` itself (part D). Open are the two searches (part C) and `Ends` for the lists of the search (parts F, D). -/

namespace N22
open Tammes Hull27

def Ends (L : List (List (Triple 22))) : Prop := ∀ (c : ℝ) (X : Fin 22 → V), IsX c X → ∀ M ∈ L, SEnd c0 c M (fun Y => Congruent Y X)
theorem IsX.le {c : ℝ} {X : Fin 22 → V} (h : IsX c X) : c ≤ c0 := c_le_c0 (by exact_mod_cast h.hi)

variable {L L' : List (List (Triple 22))} {M : List (Triple 22)}
theorem Ends.of_out (h : ∀ l ∈ L, SOut c0 l) : Ends L := fun _ _ hX M hM => (h M hM).toEnd hX.le
theorem Ends.nil : Ends [] := fun _ _ _ _ h => absurd h (by simp)
theorem Ends.cons (a : ∀ (c : ℝ) (X : Fin 22 → V), IsX c X → SEnd c0 c M (fun Y => Congruent Y X)) (b : Ends L) : Ends (M :: L) := fun c X hX N hN => by
  rcases List.mem_cons.mp hN with rfl | h
  · exact a c X hX
  · exact b c X hX N h
theorem Ends.append (a : Ends L) (b : Ends L') : Ends (L ++ L') := fun c X hX M hM => (List.mem_append.mp hM).elim (a c X hX M) (b c X hX M)

/-- the reference: a neighbourhood of size 2617/250000 is enough -/
theorem faces_end (near : ∀ c : ℝ, c ≤ 710306258579791 / 10 ^ 15 → SNear c0 c edges faces prod (2617 / 250000)) (c : ℝ) (X : Fin 22 → V) (hX : IsX c X) :
    SEnd c0 c faces (fun Y => Congruent Y X) :=
  (near c (by exact_mod_cast hX.hi)).nears.toEnd (fun p hp Y s k => by
    obtain rfl := List.mem_singleton.mp hp
    exact local_unique c X hX Y s k) fun _ _ h => h.of_comp

theorem tammes22_rest {left8 : List (List (Triple 22))} (search : SSearchD c0 4 7 (faces :: left)) (search8 : SSearch8 c0 left8) (ends : Ends (faces :: left)) (ends8 : Ends left8) : Tammes22 := by
  refine tammes22_of_unique fun c X hX Y hY => ?_
  exact end_of_cases (G := fun Y => Congruent Y X) (none23) (exists_hull.hull c0_nonneg c0_lt_one) (search_of search search8) (ends.append ends8 c X hX) hX.le hY

end N22
#print axioms N22.tammes22_rest
