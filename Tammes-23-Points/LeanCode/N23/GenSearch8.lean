import N23.GenAll8
import N23.GenMaps8
import N23.GenPrices
import N23.Gate8
import Tammes.MainDeg
import N23.Opp
import Tammes.WideBridge

/-! # The search for 23 points: a hull with one vertex of degree 8 is one of the maps `left8`, or its mirror image is (written by work/C/genw/mkw8.py) -/

set_option maxRecDepth 20000
noncomputable section
namespace N23
open Tammes Tammes.Wide Tammes.CertK Hull27 Hull27.Atlas

theorem roots8_eq : roots8 = [([0, 14, 8, 0], E00.R), ([0, 15, 6, 1], E01.R), ([0, 16, 4, 2], E02.R), ([0, 17, 2, 3], E03.R), ([1, 12, 9, 0], E04.R), ([1, 13, 7, 1], E05.R), ([1, 14, 5, 2], E06.R), ([1, 15, 3, 3], E07.R), ([2, 10, 10, 0], E08.R), ([2, 11, 8, 1], E09.R), ([2, 12, 6, 2], E10.R), ([3, 8, 11, 0], E11.R), ([3, 9, 9, 1], E12.R), ([3, 10, 7, 2], E13.R), ([4, 6, 12, 0], E14.R), ([4, 7, 10, 1], E15.R), ([5, 4, 13, 0], E16.R)] := by decide +kernel
theorem shuts8 : ∀ p ∈ roots8, WideW.Shuts8 23 J8W [p.1.getD 0 0, p.1.getD 1 0, p.1.getD 2 0, p.1.getD 3 0 + 1] p.2 := by
  rw [roots8_eq]; intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [E00.shuts, E01.shuts, E02.shuts, E03.shuts, E04.shuts, E05.shuts, E06.shuts, E07.shuts, E08.shuts, E09.shuts, E10.shuts, E11.shuts, E12.shuts, E13.shuts, E14.shuts, E15.shuts, E16.shuts]
theorem len8 : ∀ p ∈ roots8, p.1.length = 4 := by rw [roots8_eq]; decide +kernel

/-- **The search from a vertex of degree 8** -/
theorem search8h {Y : Fin 23 → V} {T : Atlas 23} {R g : Fin 23 → Fin 23 → ℝ} (H : IsHull T c0 Y R g) (s : Sep c0 Y) (cl : Clique T) {h : Fin 23} (h8 : (T.nbr h).card = 8)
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

end N23
