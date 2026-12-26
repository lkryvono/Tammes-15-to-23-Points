import N19.GenAll8
import N19.GenMaps8
import N19.GenPrices
import N19.Gate8
import Tammes.MainDeg
import N19.Opp
import Tammes.WideBridge

/-! # The search for 19 points: a hull with one vertex of degree 8 is one of the maps `left8`, or its mirror image is (written by work/C/genw/mkw8.py) -/

noncomputable section
namespace N19
open Tammes Tammes.Wide Tammes.CertK Hull27 Hull27.Atlas

theorem roots8_eq : roots8 = [([0, 14, 4, 0], E00.R), ([0, 15, 2, 1], E01.R), ([0, 16, 0, 2], E02.R), ([1, 12, 5, 0], E03.R), ([1, 13, 3, 1], E04.R), ([1, 14, 1, 2], E05.R), ([2, 10, 6, 0], E06.R), ([2, 11, 4, 1], E07.R), ([2, 12, 2, 2], E08.R), ([2, 13, 0, 3], E09.R), ([3, 8, 7, 0], E10.R), ([3, 9, 5, 1], E11.R), ([3, 10, 3, 2], E12.R), ([3, 11, 1, 3], E13.R), ([4, 6, 8, 0], E14.R), ([4, 7, 6, 1], E15.R), ([4, 9, 2, 3], E16.R)] := by decide +kernel
theorem shuts8 : ∀ p ∈ roots8, WideW.Shuts8 19 J8W [p.1.getD 0 0, p.1.getD 1 0, p.1.getD 2 0, p.1.getD 3 0 + 1] p.2 := by
  rw [roots8_eq]; intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [E00.shuts, E01.shuts, E02.shuts, E03.shuts, E04.shuts, E05.shuts, E06.shuts, E07.shuts, E08.shuts, E09.shuts, E10.shuts, E11.shuts, E12.shuts, E13.shuts, E14.shuts, E15.shuts, E16.shuts]
theorem len8 : ∀ p ∈ roots8, p.1.length = 4 := by rw [roots8_eq]; decide +kernel

/-- **The search from a vertex of degree 8** -/
theorem search8h {Y : Fin 19 → V} {T : Atlas 19} {R g : Fin 19 → Fin 19 → ℝ} (H : IsHull T c0 Y R g) (s : Sep c0 Y) (cl : Clique T) {h : Fin 19} (h8 : (T.nbr h).card = 8)
    (reg : ∀ v, v ≠ h → 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) : ∃ l ∈ left8, ∃ σ, Shows T σ l ∨ Shows T.flip σ l := by
  obtain ⟨n, W, hW, cn, u, e, x, hx, hu⟩ := words8 H s cl h8 reg
  have sh := shuts8 _ hW
  have ln := len8 _ hW
  obtain ⟨n0, n1, n2, n3, rfl⟩ : ∃ a b c d, n = [a, b, c, d] := by
    match n, ln with
    | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
  have r := H.sphere.toRegular
  have pr : Prices4 T gV (gM4 Q) := by
    have e1 : Opp.V = gV := rfl
    have e2 : Opp.Q = Q := by decide +kernel
    have := Opp.prices H s; rwa [e1, e2] at this
  show ∃ l ∈ Gen.mapsFrom _ HH8 0 nH8, _
  rw [maps_eq]
  exact found8 good8 (by norm_num) (by norm_num) sh H.sphere H.linked cl H.degsum h8 reg cn (colJ_ok r sy hV pr)
    (colJ_ok (flip_regular r r.pure) sy hV (prices_flip r sy pr)) ⟨u, e, x, hx, hu⟩

/-- the same as a statement for the assembly (Tammes/MainDeg.lean) -/
theorem search8 : SSearch8 c0 left8 := fun _ _ _ _ s H cl _ h8 d => search8h H s cl h8 d

end N19
