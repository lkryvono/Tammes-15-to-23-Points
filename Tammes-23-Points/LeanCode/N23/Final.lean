import N23.Search
import N23.Loc
import N23.More

/-! # 23 points: the last step

`Ends L`: every configuration at least as good as the reference `X` whose triangulation is in the list `L` is the reference (up to an isometry and the numbering; on the core). Two ways to prove it:
`Ends.of_out` (the triangulation is impossible for the cutoff `c0`) and a neighbourhood of the reference with local uniqueness (N23/Lf*E.lean); some triangulations are impossible only
for `c` itself (part D). Open are the two searches (part C) and `Ends` for the lists of the search (parts F, D). -/

namespace N23
open Tammes Hull27

def Ends (L : List (List (Triple 23))) : Prop := ∀ (c : ℝ) (X : Fin 23 → V), IsX c X → ∀ M ∈ L, SEnd c0 c M (Core X)
theorem IsX.le {c : ℝ} {X : Fin 23 → V} (h : IsX c X) : c ≤ c0 := c_le_c0 (by exact_mod_cast h.hi)

variable {L L' : List (List (Triple 23))} {M : List (Triple 23)}
theorem Ends.of_out (h : ∀ l ∈ L, SOut c0 l) : Ends L := fun _ _ hX M hM => (h M hM).toEnd hX.le
theorem Ends.nil : Ends [] := fun _ _ _ _ h => absurd h (by simp)
theorem Ends.cons (a : ∀ (c : ℝ) (X : Fin 23 → V), IsX c X → SEnd c0 c M (Core X)) (b : Ends L) : Ends (M :: L) := fun c X hX N hN => by
  rcases List.mem_cons.mp hN with rfl | h
  · exact a c X hX
  · exact b c X hX N h
theorem Ends.append (a : Ends L) (b : Ends L') : Ends (L ++ L') := fun c X hX M hM => (List.mem_append.mp hM).elim (a c X hX M) (b c X hX M)

theorem tammes23_rest {L left8 : List (List (Triple 23))} (search : SSearchD c0 4 7 L) (search8 : SSearch8 c0 left8) (ends : Ends L) (ends8 : Ends left8) : Tammes23 := by
  refine tammes23_of_unique fun c X hX Y hY => ?_
  exact end_of_cases (G := Core X) (none24) (exists_hull.hull c0_nonneg c0_lt_one) (search_of search search8) (ends.append ends8 c X hX) hX.le hY

end N23
#print axioms N23.tammes23_rest
