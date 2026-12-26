import Tammes.CertHull
import Tammes.CertCover
import Tammes.MainGrid
import N18.C16_0
import N18.C16_1
import N18.C16_2
import N18.C16_3
import N18.C16_4
import N18.C16_5
import N18.C16_6
import N18.C16_7
import N18.C16_8
import N18.C16_9
import N18.C16_10
import N18.C16_11
import N18.C16_12
import N18.C16_13
import N18.C16_14

/-! # 2308 of the 2320 triangulations of `N18.left` are excluded by one certificate each (worker F, written by work/F/lp/case.py) -/

noncomputable section
namespace N18
open Tammes Tammes.CertK Tammes.Gen

theorem grid16 : Grid c0 17 T16.rows := T16.cov.grid (by norm_num)
theorem c0_lt : c0 < 1 := by unfold c0; norm_num

/-- the maps that need finer tables or several certificates -/
def hard : List ℕ := [27, 28, 30, 238, 276, 277, 1072, 1073, 1074, 1609, 1625, 1626]

theorem all_in : Nat.beq (bits (hard ++ (C16_0.L.map Prod.fst ++ (C16_1.L.map Prod.fst ++ (C16_2.L.map Prod.fst ++ (C16_3.L.map Prod.fst ++ (C16_4.L.map Prod.fst ++ (C16_5.L.map Prod.fst ++ (C16_6.L.map Prod.fst ++ (C16_7.L.map Prod.fst ++ (C16_8.L.map Prod.fst ++ (C16_9.L.map Prod.fst ++ (C16_10.L.map Prod.fst ++ (C16_11.L.map Prod.fst ++ (C16_12.L.map Prod.fst ++ (C16_13.L.map Prod.fst ++ (C16_14.L.map Prod.fst))))))))))))))))) (Nat.shiftLeft (Nat.sub (Nat.pow 2 2320) 1) 1) = true := by decide +kernel

theorem easy {k : ℕ} (h0 : 0 < k) (h1 : k < 2321) (h : k ∉ hard) : SOut c0 (mapOf 18 (hullAt (24 * fc 18) HH k)) := by
  have use : ∀ {L}, allH CT16.T 18 HH L = true → k ∈ L.map Prod.fst → SOut c0 (mapOf 18 (hullAt (24 * fc 18) HH k)) := fun {L} a m => by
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
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use C16_2.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use C16_3.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use C16_4.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use C16_5.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use C16_6.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use C16_7.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use C16_8.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use C16_9.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use C16_10.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use C16_11.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use C16_12.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use C16_13.acc c
  exact use C16_14.acc c

end N18
end
