import N19.GenMaps
import N19.GenMaps8
import N19.Search
import N19.Loc
import N19.None
import N20.Proof

/-! # 19 points: the last step

`Ends L`: every configuration at least as good as the reference `X` whose triangulation is in the list `L` is the reference (up to an isometry and the numbering; on the core). Two ways to prove it:
`Ends.of_out` (the triangulation is impossible for the cutoff `c0`) and a neighbourhood of the reference with local uniqueness (`faces_end`); some triangulations are impossible only
for `c` itself (part D). Open are the two searches (part C) and `Ends` for the lists of the search (parts F, D). -/

namespace N19
open Tammes Hull27

def Ends (L : List (List (Triple 19))) : Prop := ∀ (c : ℝ) (X : Fin 19 → V), IsX c X → ∀ M ∈ L, SEnd c0 c M (Core X)
theorem IsX.le {c : ℝ} {X : Fin 19 → V} (h : IsX c X) : c ≤ c0 := c_le_c0 (by exact_mod_cast h.hi)

variable {L L' : List (List (Triple 19))} {M : List (Triple 19)}
theorem Ends.of_out (h : ∀ l ∈ L, SOut c0 l) : Ends L := fun _ _ hX M hM => (h M hM).toEnd hX.le
theorem Ends.nil : Ends [] := fun _ _ _ _ h => absurd h (by simp)
theorem Ends.cons (a : ∀ (c : ℝ) (X : Fin 19 → V), IsX c X → SEnd c0 c M (Core X)) (b : Ends L) : Ends (M :: L) := fun c X hX N hN => by
  rcases List.mem_cons.mp hN with rfl | h
  · exact a c X hX
  · exact b c X hX N h
theorem Ends.append (a : Ends L) (b : Ends L') : Ends (L ++ L') := fun c X hX M hM => (List.mem_append.mp hM).elim (a c X hX M) (b c X hX M)

/-- the reference: a neighbourhood of size 67/10000 for the triangulation `faces` is enough -/
theorem faces_end (near : ∀ c : ℝ, c ≤ 673116887560151 / 10 ^ 15 → SNear c0 c edgesM faces prodM (67 / 10000)) (c : ℝ) (X : Fin 19 → V) (hX : IsX c X) : SEnd c0 c faces (Core X) :=
  (near c (by exact_mod_cast hX.hi)).nears.toEnd (fun p hp Y s k => by
    obtain rfl := List.mem_singleton.mp hp
    obtain ⟨R, e⟩ := local_unique c X hX _ (s.comp mir) (near_mir k)
    exact ⟨R, mir, e⟩) fun Y τ ⟨R, σ, e⟩ => ⟨R, σ.trans τ, e⟩

theorem tammes19_rest (search : SSearchD c0 4 7 (faces :: left)) (search8 : SSearch8 c0 left8) (ends : Ends (faces :: left)) (ends8 : Ends left8) (ends3 : Ends left3) : Tammes19 := by
  refine tammes19_of_unique fun c X hX Y hY => ?_
  exact end_of_cases (G := Core X) (none20 N20.tammes20) (exists_hull.hull c0_nonneg c0_lt_one) (search_of search search8) (ends.append (ends8.append ends3) c X hX) hX.le hY

end N19
#print axioms N19.tammes19_rest
