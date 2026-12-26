import Tammes.CertHull
import Tammes.CertCover
import Tammes.MainGrid
import N23.COne
import N23.C16_0
import N23.C16_1
import N23.C16_2
import N23.C16_3
import N23.C16_4
import N23.C16_5
import N23.C16_6
import N23.C16_7
import N23.C16_8
import N23.C16_9
import N23.C16_10
import N23.C16_11
import N23.C16_12
import N23.C16_13
import N23.C16_14
import N23.C16_15
import N23.C16_16
import N23.C16_17
import N23.C16_18
import N23.C16_19
import N23.C16_20
import N23.C16_21
import N23.C16_22
import N23.C16_23
import N23.C16_24
import N23.C16_25
import N23.C16_26
import N23.C16_27
import N23.C16_28
import N23.C16_29
import N23.C16_30
import N23.C32_0
import N23.C32_1
import N23.C32_2
import N23.C32_3
import N23.C32_4

/-! # The triangulations with one certificate each (worker F, written by work/F/lp/case2.py) -/

noncomputable section
namespace N23
open Tammes Tammes.CertK Tammes.Gen

theorem gr16 : Grid c0 17 T16.rows := T16.cov.grid (by norm_num)
theorem gr32 : Grid c0 33 T32.rows := T32.cov.grid (by norm_num)

/-- the maps that need several certificates -/
def hard : List ℕ := [104, 128, 129, 158, 292, 340, 341, 401, 403, 404, 405, 409, 410, 429, 431, 433, 435, 449, 477, 480, 487, 489, 501, 506, 512, 513, 515, 516, 517, 519, 537, 538, 539, 543, 544, 545, 546, 547, 566, 572, 578, 581, 587, 588, 589, 810, 814, 815, 853, 858, 861, 917, 918, 926, 933, 935, 936, 1034, 1039, 1070, 1071, 1072, 1145, 1190, 1349, 1528, 1561, 1568, 1576, 1577, 1579, 1585, 1599, 1600, 1602, 1650, 1659, 1660, 1668, 1670, 1677, 1679, 1689, 1833, 1835, 1837, 1850, 1908, 1958, 2014, 2020, 2028, 2036, 2037, 2175, 2399, 2400, 2406, 2460, 2461, 2470, 2471, 2472, 2473, 2482, 2557, 2560, 2574, 2575, 2576, 2579, 2589, 2592, 2617, 2618, 2619, 2621, 2641, 2818, 2820, 2837, 2838, 2839, 2843, 2844, 2850, 2852, 2853, 2856, 2857, 2863, 2878, 2879, 2880, 2882, 2885, 2888, 2892, 2902, 3083, 3106, 3173, 3174, 3190, 3191, 3196, 3238, 3239, 3257, 3275, 3294, 3295, 3305, 3377, 3416, 3417, 3418, 3420, 3430, 3434, 3436, 3437, 3460, 3479, 3519, 3618, 3749, 3780, 3825, 3849, 3862, 3863, 3880, 3899, 3901, 3902, 3903, 3905, 3908, 3912, 3915, 3916, 4002, 4101, 4102, 4104, 4107, 4109, 4110, 4114, 4118, 4119, 4120, 4122, 4123, 4148, 4308, 4424, 4431, 4434, 4615, 4673, 4674, 4675, 4694, 4696, 4698, 4710, 4717, 4719, 4721, 4778, 4810, 4996, 5005, 5118, 5119, 5120, 5121, 5122, 5123, 5124, 5125, 5126, 5135, 5161, 5187, 5188, 5239]
theorem all_in : Nat.beq (bits (hard ++ (C16_0.L.map Prod.fst ++ (C16_1.L.map Prod.fst ++ (C16_2.L.map Prod.fst ++ (C16_3.L.map Prod.fst ++ (C16_4.L.map Prod.fst ++ (C16_5.L.map Prod.fst ++ (C16_6.L.map Prod.fst ++ (C16_7.L.map Prod.fst ++ (C16_8.L.map Prod.fst ++ (C16_9.L.map Prod.fst ++ (C16_10.L.map Prod.fst ++ (C16_11.L.map Prod.fst ++ (C16_12.L.map Prod.fst ++ (C16_13.L.map Prod.fst ++ (C16_14.L.map Prod.fst ++ (C16_15.L.map Prod.fst ++ (C16_16.L.map Prod.fst ++ (C16_17.L.map Prod.fst ++ (C16_18.L.map Prod.fst ++ (C16_19.L.map Prod.fst ++ (C16_20.L.map Prod.fst ++ (C16_21.L.map Prod.fst ++ (C16_22.L.map Prod.fst ++ (C16_23.L.map Prod.fst ++ (C16_24.L.map Prod.fst ++ (C16_25.L.map Prod.fst ++ (C16_26.L.map Prod.fst ++ (C16_27.L.map Prod.fst ++ (C16_28.L.map Prod.fst ++ (C16_29.L.map Prod.fst ++ (C16_30.L.map Prod.fst ++ (C32_0.L.map Prod.fst ++ (C32_1.L.map Prod.fst ++ (C32_2.L.map Prod.fst ++ (C32_3.L.map Prod.fst ++ (C32_4.L.map Prod.fst)))))))))))))))))))))))))))))))))))))) (Nat.shiftLeft (Nat.sub (Nat.pow 2 5301) 1) 1) = true := by decide +kernel

theorem easy {k : ℕ} (h0 : 0 < k) (h1 : k < 5302) (h : k ∉ hard) : SOut c0 (mapOf 23 (hullAt (24 * fc 23) HH k)) := by
  have use16 : ∀ {L}, allH CT16.T 23 HH L = true → k ∈ L.map Prod.fst → SOut c0 (mapOf 23 (hullAt (24 * fc 23) HH k)) := fun {L} a m => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp m
    exact allH_sound c0_lt gr16 CT16.small CT16.ok a p hp
  have use32 : ∀ {L}, allH PT32.T 23 HH L = true → k ∈ L.map Prod.fst → SOut c0 (mapOf 23 (hullAt (24 * fc 23) HH k)) := fun {L} a m => by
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
  · exact use16 C16_9.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use16 C16_10.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use16 C16_11.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use16 C16_12.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use16 C16_13.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use16 C16_14.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use16 C16_15.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use16 C16_16.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use16 C16_17.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use16 C16_18.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use16 C16_19.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use16 C16_20.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use16 C16_21.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use16 C16_22.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use16 C16_23.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use16 C16_24.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use16 C16_25.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use16 C16_26.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use16 C16_27.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use16 C16_28.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use16 C16_29.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use16 C16_30.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use32 C32_0.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use32 C32_1.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use32 C32_2.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use32 C32_3.acc c
  exact use32 C32_4.acc c

end N23
end
