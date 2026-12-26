import Tammes.LocBox
import Tammes.LocPass
import N18.CTree0
import N18.Final
import N18.LeafP0
import N18.LeafP1
import N18.LeafP2
import N18.LeafP3
import N18.LeafP4

/-! # 18 points: the triangulation of the reference leads to its neighbourhood (worker D)

The chain of boxes ends in five boxes (`into0`, worker F). In each of them weighted angle sums around the reference (`Tammes/LocPass.lean`) either give a contradiction or
bring all products on the edges within `363 / 64000` of the reference. -/

namespace N18
open Tammes Tammes.Loc.K

section
open Tammes.CertK Tammes.Gen

theorem ref_code : triples 18 M0.F = faces := by
  rw [show M0.F = conv (fc 18) (hullAt (24 * fc 18) HH 0) from M0.code, triples_conv, map0]
theorem ref_into : Into c0 faces M0.X0 [M0.X19, M0.X31, M0.X32, M0.X45, M0.X46] := ref_code ▸ into0
end

theorem leaf_is : Leaf.frame0.Is edges faces := ⟨rfl, Leaf.ok0, Leaf.unit0, by decide +kernel, by decide +kernel⟩

theorem c0_eq : c0 = ((648697 : ℤ) : ℝ) / ((1000000 : ℤ) : ℝ) := by unfold c0; norm_num
theorem prod_eq (i j : Fin 18) : prod i j = (gr Leaf.frame0.T i j : ℝ) / 10 ^ 24 := by
  unfold prod
  congr 2
  revert i j
  decide +kernel

theorem enter0 : enter faces edges faces 648697 1000000 648697 1000000 Leaf.frame0.T ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] M0.X19 Leaf.start0 = true := by decide +kernel
theorem enter1 : enter faces edges faces 648697 1000000 648697 1000000 Leaf.frame0.T ![0, 1, 6, 7, 4, 15, 2, 3, 8, 17, 10, 12, 11, 14, 13, 5, 16, 9] M0.X31 Leaf.start1 = true := by decide +kernel
theorem enter2 : enter faces edges faces 648697 1000000 648697 1000000 Leaf.frame0.T ![14, 7, 11, 1, 4, 9, 2, 8, 3, 17, 13, 12, 6, 0, 10, 5, 16, 15] M0.X32 Leaf.start2 = true := by decide +kernel
theorem enter3 : enter faces edges faces 648697 1000000 648697 1000000 Leaf.frame0.T ![0, 1, 6, 7, 4, 15, 2, 3, 8, 17, 10, 12, 11, 14, 13, 5, 16, 9] M0.X45 Leaf.start3 = true := by decide +kernel
theorem enter4 : enter faces edges faces 648697 1000000 648697 1000000 Leaf.frame0.T ![6, 9, 13, 17, 16, 7, 0, 5, 15, 1, 11, 10, 14, 2, 12, 8, 4, 3] M0.X46 Leaf.start4 = true := by decide +kernel

/-- **The triangulation of the reference leads to its neighbourhood.** -/
theorem near : ∀ c : ℝ, c ≤ 648695832223217 / 10 ^ 15 → SNear c0 c edges faces prod (363 / 64000) := fun c hc => by
  have cc : c ≤ c0 := hc.trans (by unfold c0; norm_num)
  refine near_of_into' c0_lt' (CertK.Same.refl _) M0.root ref_into cc fun B hB Y σ s r => ?_
  have s := s.mono cc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl | rfl | rfl | rfl
  · exact absurd r (leaf_is.dead c0_eq c0_eq enter0 (Leaf.frame0.goes_pass Leaf.ok0 Leaf.pass0) Y σ s)
  · exact absurd r (leaf_is.dead c0_eq c0_eq enter1 (Leaf.frame0.goes_pass Leaf.ok0 Leaf.pass1) Y σ s)
  · exact absurd r (leaf_is.dead c0_eq c0_eq enter2 (Leaf.frame0.goes_pass Leaf.ok0 Leaf.pass2) Y σ s)
  · exact leaf_is.near c0_eq c0_eq enter3 (by norm_num) (Leaf.frame0.goes_pass Leaf.ok0 Leaf.pass3) (by decide +kernel) (fun _ h => h) prod_eq (by norm_num) Y σ s r
  · exact leaf_is.near c0_eq c0_eq enter4 (by norm_num) (Leaf.frame0.goes_pass Leaf.ok0 Leaf.pass4) (by decide +kernel) (fun _ h => h) prod_eq (by norm_num) Y σ s r

end N18
#print axioms N18.near
