import Tammes.CertHull
import Tammes.CertCover
import Tammes.MainGrid
import N15.C16_0
import N15.C16_1
import N15.C16_2

/-! # 459 of the 478 triangulations of `N15.left` are excluded by one certificate each (worker F, written by work/F/lp/case.py) -/

noncomputable section
namespace N15
open Tammes Tammes.CertK Tammes.Gen

theorem grid16 : Grid c0 17 T16.rows := T16.cov.grid (by norm_num)
theorem c0_lt : c0 < 1 := by unfold c0; norm_num

/-- the maps that need finer tables or several certificates -/
def hard : List ℕ := [1, 2, 4, 10, 11, 13, 14, 23, 178, 221, 222, 289, 290, 295, 332, 375, 384, 387, 389]

theorem all_in : Nat.beq (bits (hard ++ (C16_0.L.map Prod.fst ++ (C16_1.L.map Prod.fst ++ (C16_2.L.map Prod.fst))))) (Nat.shiftLeft (Nat.sub (Nat.pow 2 478) 1) 1) = true := by decide +kernel

theorem easy {k : ℕ} (h0 : 0 < k) (h1 : k < 479) (h : k ∉ hard) : SOut c0 (mapOf 15 (hullAt (24 * fc 15) HH k)) := by
  have use : ∀ {L}, allH CT16.T 15 HH L = true → k ∈ L.map Prod.fst → SOut c0 (mapOf 15 (hullAt (24 * fc 15) HH k)) := fun {L} a m => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp m
    exact allH_sound c0_lt grid16 CT16.small CT16.ok a p hp
  have c := cover all_in h0 h1
  rw [List.mem_append] at c
  replace c := c.resolve_left h
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use C16_0.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use C16_1.acc c
  exact use C16_2.acc c

end N15
end
