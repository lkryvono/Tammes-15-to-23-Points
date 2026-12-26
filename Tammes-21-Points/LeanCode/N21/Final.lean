import N21.GenMaps
import N21.Search
import N21.Loc
import N21.None

/-! # 21 points: the last step

`Ends L`: every configuration at least as good as the reference `X` whose triangulation is in the list `L` is the reference (up to an isometry and the numbering). Two ways to prove it:
`Ends.of_out` (the triangulation is impossible for the cutoff `c0`) and a neighbourhood of the reference with local uniqueness (`faces_end`); some triangulations are impossible only
for `c` itself (part D). Open are the two searches (part C) and `Ends` for the lists of the search (parts F, D). -/

namespace N21
open Tammes Hull27

def Ends (L : List (List (Triple 21))) : Prop := ∀ (c : ℝ) (X : Fin 21 → V), IsX c X → ∀ M ∈ L, SEnd c0 c M (fun Y => Congruent Y X)
theorem IsX.le {c : ℝ} {X : Fin 21 → V} (h : IsX c X) : c ≤ c0 := c_le_c0 (by exact_mod_cast h.hi)

variable {L L' : List (List (Triple 21))} {M : List (Triple 21)}
theorem Ends.of_out (h : ∀ l ∈ L, SOut c0 l) : Ends L := fun _ _ hX M hM => (h M hM).toEnd hX.le
theorem Ends.nil : Ends [] := fun _ _ _ _ h => absurd h (by simp)
theorem Ends.cons (a : ∀ (c : ℝ) (X : Fin 21 → V), IsX c X → SEnd c0 c M (fun Y => Congruent Y X)) (b : Ends L) : Ends (M :: L) := fun c X hX N hN => by
  rcases List.mem_cons.mp hN with rfl | h
  · exact a c X hX
  · exact b c X hX N h
theorem Ends.append (a : Ends L) (b : Ends L') : Ends (L ++ L') := fun c X hX M hM => (List.mem_append.mp hM).elim (a c X hX M) (b c X hX M)

/-- the reference: a neighbourhood of size 1913/1000000 is enough -/
theorem faces_end (near : ∀ c : ℝ, c ≤ 699498431066477 / 10 ^ 15 → SNear c0 c edges faces prod (1913 / 1000000)) (c : ℝ) (X : Fin 21 → V) (hX : IsX c X) :
    SEnd c0 c faces (fun Y => Congruent Y X) :=
  (near c (by exact_mod_cast hX.hi)).nears.toEnd (fun p hp Y s k => by
    obtain rfl := List.mem_singleton.mp hp
    exact local_unique c X hX Y s k) fun _ _ h => h.of_comp

theorem tammes21_rest {left8 : List (List (Triple 21))} (h22 : N22.Tammes22) (search : SSearchD c0 4 7 (faces :: left)) (search8 : SSearch8 c0 left8) (ends : Ends (faces :: left)) (ends8 : Ends left8) : Tammes21 := by
  refine tammes21_of_unique fun c X hX Y hY => ?_
  exact end_of_cases (G := fun Y => Congruent Y X) (none22 h22) (exists_hull.hull c0_nonneg c0_lt_one) (search_of search search8) (ends.append ends8 c X hX) hX.le hY

end N21
#print axioms N21.tammes21_rest
