import Tammes.CertHull
import Tammes.CertCover
import Tammes.MainGrid
import N22.COne
import N22.C16_0
import N22.C16_1
import N22.C16_2
import N22.C16_3
import N22.C16_4
import N22.C16_5
import N22.C16_6
import N22.C16_7
import N22.C16_8
import N22.C32_0
import N22.C32_1

/-! # The triangulations with one certificate each (worker F, written by work/F/lp/case2.py) -/

noncomputable section
namespace N22
open Tammes Tammes.CertK Tammes.Gen

theorem gr16 : Grid c0 17 T16.rows := T16.cov.grid (by norm_num)
theorem gr32 : Grid c0 33 T32.rows := T32.cov.grid (by norm_num)

/-- the maps that need several certificates -/
def hard : List ℕ := [24, 25, 26, 27, 106, 112, 151, 152, 154, 158, 171, 210, 212, 213, 215, 216, 217, 235, 270, 277, 307, 317, 346, 350, 369, 373, 375, 445, 496, 543, 547, 559, 633, 638, 645, 659, 665, 670, 673, 676, 680, 681, 773, 781, 810, 812, 813, 852, 854, 882, 899, 926, 963, 997, 1002, 1004, 1006, 1009, 1010, 1011, 1019, 1044, 1051, 1052, 1117, 1121, 1122, 1132, 1145, 1159, 1251, 1260, 1262, 1301, 1303, 1304, 1343, 1354, 1413]
theorem all_in : Nat.beq (bits (hard ++ (C16_0.L.map Prod.fst ++ (C16_1.L.map Prod.fst ++ (C16_2.L.map Prod.fst ++ (C16_3.L.map Prod.fst ++ (C16_4.L.map Prod.fst ++ (C16_5.L.map Prod.fst ++ (C16_6.L.map Prod.fst ++ (C16_7.L.map Prod.fst ++ (C16_8.L.map Prod.fst ++ (C32_0.L.map Prod.fst ++ (C32_1.L.map Prod.fst))))))))))))) (Nat.shiftLeft (Nat.sub (Nat.pow 2 1434) 1) 1) = true := by decide +kernel

theorem easy {k : ℕ} (h0 : 0 < k) (h1 : k < 1435) (h : k ∉ hard) : SOut c0 (mapOf 22 (hullAt (24 * fc 22) HH k)) := by
  have use16 : ∀ {L}, allH CT16.T 22 HH L = true → k ∈ L.map Prod.fst → SOut c0 (mapOf 22 (hullAt (24 * fc 22) HH k)) := fun {L} a m => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp m
    exact allH_sound c0_lt gr16 CT16.small CT16.ok a p hp
  have use32 : ∀ {L}, allH PT32.T 22 HH L = true → k ∈ L.map Prod.fst → SOut c0 (mapOf 22 (hullAt (24 * fc 22) HH k)) := fun {L} a m => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp m
    exact allH_sound c0_lt gr32 PT32.tabs.sl PT32.tabs.t a p hp
  have c := cover all_in h0 h1
  rw [List.mem_append] at c
  replace c := c.resolve_left h
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use16 C16_0.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use16 C16_1.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use16 C16_2.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use16 C16_3.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use16 C16_4.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use16 C16_5.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use16 C16_6.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use16 C16_7.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use16 C16_8.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use32 C32_0.acc c
  exact use32 C32_1.acc c

end N22
end
