import Tammes.MainCases
import Tammes.GeoMain
import N19.Ref
import N19.GenRef
import N19.More

/-! # 19 points: the main theorem from the open statements

`Rest19`: what has to be proved. The existence of the reference is in N19/Ref.lean.

The hull of the reference has one square facet, `2, 3, 8, 9`, so it has two triangulations (N19/GenRef.lean): `faces` with the edge `2 8`, `faces2` with the edge `3 9`. `mir` (labels) maps one to
the mirror image of the other and changes the inner products of the core by less than 2/10^12, so the search leaves only `faces`. Local uniqueness is proved for `faces2` and the inner products
`prod` on `edges`; for `faces` this is `prodM` on `edgesM` (`near_mir`). The point number 12 is free. -/

namespace N19
open Tammes Hull27
open scoped RealInnerProductSpace

/-- the 45 edges of the hull between points of the core (6 more edges contain the free point) -/
def edges : List (Fin 19 × Fin 19) := [(0, 3), (0, 8), (0, 14), (0, 16), (0, 17), (1, 6), (1, 8), (1, 9), (1, 14), (1, 15), (1, 18), (2, 3), (2, 5), (2, 9), (2, 10), (2, 13), (3, 8), (3, 9),
  (3, 13), (3, 17), (4, 7), (4, 10), (4, 11), (4, 13), (5, 6), (5, 9), (5, 10), (5, 11), (6, 9), (6, 11), (6, 15), (7, 13), (7, 16), (7, 17), (8, 9), (8, 14),
  (10, 11), (10, 13), (11, 15), (13, 17), (14, 16), (14, 18), (15, 18), (16, 17), (16, 18)]

/-- the inner products of the rounded table -/
noncomputable def prod (i j : Fin 19) : ℝ := (RefK.tp table i j : ℝ) / 10 ^ 24

/-- the symmetry of the core that exchanges the two triangulations, with a reflection -/
def mirF : Fin 19 → Fin 19 := ![0, 13, 9, 8, 15, 5, 10, 18, 3, 2, 6, 11, 12, 1, 17, 4, 16, 14, 7]
theorem mir_mir : ∀ i, mirF (mirF i) = i := by decide +kernel
def mir : Equiv.Perm (Fin 19) := ⟨mirF, mirF, mir_mir, mir_mir⟩
/-- the edges and inner products for the triangulation `faces` -/
def edgesM : List (Fin 19 × Fin 19) := edges.map fun e => (mirF e.1, mirF e.2)
def tpM (i j : Fin 19) : ℤ := RefK.tp table (mirF i) (mirF j)
noncomputable def prodM (i j : Fin 19) : ℝ := (tpM i j : ℝ) / 10 ^ 24

theorem mir_faces : ∀ f ∈ faces2, (mirF f.2.2, mirF f.2.1, mirF f.1) ∈ faces ∨ (mirF f.2.1, mirF f.1, mirF f.2.2) ∈ faces ∨ (mirF f.1, mirF f.2.2, mirF f.2.1) ∈ faces := by decide +kernel

theorem near_mir {del : ℝ} {Y : Fin 19 → V} (h : Near edgesM faces prodM del Y) : Near edges faces2 prod del (Y ∘ mir) := by
  obtain ⟨h1, s, hs, h2⟩ := h
  refine ⟨fun e he => ?_, -s, hs.symm.imp (fun h => by rw [h]; norm_num) (fun h => by rw [h]), fun f hf => ?_⟩
  · have := h1 _ (List.mem_map.mpr ⟨e, he, rfl⟩)
    simp only [prodM, tpM, mir_mir] at this
    exact this
  · have r := fun a b c : V => det3_rev a b c
    have t := fun a b c : V => det3_rot a b c
    show 0 < -s * det3 (Y (mirF f.1)) (Y (mirF f.2.1)) (Y (mirF f.2.2))
    rcases mir_faces f hf with q | q | q
    · have := h2 _ q; dsimp only at this; rw [r] at this; linarith
    · have := h2 _ q; dsimp only at this; rw [t, r] at this; linarith
    · have := h2 _ q; dsimp only at this; rw [← t, r] at this; linarith

theorem c_le_c0 {c : ℝ} (h : c ≤ 673116887560151 / 10 ^ 15) : c ≤ c0 := h.trans (by unfold c0; norm_num)

/-- `Y` agrees with `X` on the core, after an isometry and a numbering -/
def Core (X Y : Fin 19 → V) : Prop := ∃ (R : V ≃ₗᵢ[ℝ] V) (σ : Equiv.Perm (Fin 19)), ∀ i, i ≠ 12 → R (Y (σ i)) = X i

/-- The open statements. `left`: the triangulations that the search leaves besides `faces`; `del`: size of the neighbourhood, in inner products of `edges`. -/
structure Rest19 (left : List (List (Triple 19))) (del : ℝ) : Prop where
  /-- no 20 points -/
  none : SNone 20 c0
  /-- C: the search -/
  search : SSearch c0 (faces :: left)
  /-- F: certificates of the triangulations that are left -/
  out : ∀ l ∈ left, SOut c0 l
  /-- F: from the triangulation of the reference to its neighbourhood -/
  near : ∀ c : ℝ, c ≤ 673116887560151 / 10 ^ 15 → SNear c0 c edgesM faces prodM del
  /-- D: local uniqueness of the core -/
  unique : ∀ (c : ℝ) (X : Fin 19 → V), IsX c X → ∀ Y : Fin 19 → V, Sep c Y → Near edges faces2 prod del Y → ∃ R : V ≃ₗᵢ[ℝ] V, ∀ i, i ≠ 12 → R (Y i) = X i

/-- **The main theorem from the open statements.** -/
theorem Rest19.tammes19 {left : List (List (Triple 19))} {del : ℝ} (H : Rest19 left del) : Tammes19 := by
  refine tammes19_of_unique fun c X h Y hY => ?_
  have hi : c ≤ 673116887560151 / 10 ^ 15 := by exact_mod_cast h.hi
  refine end_of_cases (G := Core X) H.none (exists_hull.hull c0_nonneg c0_lt_one) H.search (fun M hM => ?_) (c_le_c0 hi) hY
  rcases List.mem_cons.mp hM with rfl | hM
  · exact (H.near c hi).nears.toEnd (fun p hp Y s n => by
        obtain rfl := List.mem_singleton.mp hp
        obtain ⟨R, e⟩ := H.unique c X h _ (s.comp mir) (near_mir n)
        exact ⟨R, mir, e⟩) fun Y τ ⟨R, σ, e⟩ => ⟨R, σ.trans τ, e⟩
  · exact (H.out M hM).toEnd (c_le_c0 hi)

end N19
#print axioms N19.Rest19.tammes19
