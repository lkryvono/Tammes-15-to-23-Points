import Tammes.CertHull
import Tammes.CertCover
import Tammes.MainGrid
import N19.COne
import N19.C16_0
import N19.C16_1
import N19.C16_2
import N19.C16_3
import N19.C16_4
import N19.C16_5
import N19.C16_6
import N19.C16_7
import N19.C16_8
import N19.C32_0
import N19.C32_1

/-! # The triangulations with one certificate each (worker F, written by work/F/lp/case2.py) -/

noncomputable section
namespace N19
open Tammes Tammes.CertK Tammes.Gen

theorem gr16 : Grid c0 17 T16.rows := T16.cov.grid (by norm_num)
theorem gr32 : Grid c0 33 T32.rows := T32.cov.grid (by norm_num)

/-- the maps that need several certificates -/
def hard : List ℕ := [6, 27, 32, 34, 36, 38, 41, 42, 44, 45, 48, 49, 51, 52, 55, 56, 61, 62, 69, 76, 79, 85, 88, 151, 188, 190, 228, 229, 230, 234, 236, 237, 243, 244, 252, 254, 255, 268, 270, 275, 276, 277, 293, 296, 297, 302, 312, 314, 315, 317, 318, 380, 529, 603, 605, 609, 610, 612, 613, 614, 615, 617, 619, 621, 624, 627, 628, 629, 630, 631, 632, 633, 634, 635, 636, 638, 639, 667, 689, 711, 716, 740, 743, 745, 747, 750, 755, 759, 760, 769, 786, 788, 790, 801, 819, 850, 859, 861, 893, 902, 905, 955, 969, 973, 986, 987, 989, 990, 993, 995, 998, 1003, 1004, 1007, 1008, 1024, 1059, 1065, 1088, 1110, 1111, 1116, 1119, 1120, 1121, 1122, 1123, 1127, 1129, 1130, 1131, 1132, 1139, 1143, 1144, 1165, 1167, 1169, 1170, 1180, 1183, 1184, 1185, 1186, 1187, 1192, 1209, 1212, 1222, 1225, 1229, 1234, 1240, 1245, 1246, 1248, 1249, 1250, 1251, 1252, 1253, 1254, 1256, 1257, 1258, 1259, 1260, 1261, 1262, 1288, 1307, 1308, 1311, 1314, 1331, 1333, 1368, 1391, 1411, 1530, 1531]
theorem all_in : Nat.beq (bits (hard ++ (C16_0.L.map Prod.fst ++ (C16_1.L.map Prod.fst ++ (C16_2.L.map Prod.fst ++ (C16_3.L.map Prod.fst ++ (C16_4.L.map Prod.fst ++ (C16_5.L.map Prod.fst ++ (C16_6.L.map Prod.fst ++ (C16_7.L.map Prod.fst ++ (C16_8.L.map Prod.fst ++ (C32_0.L.map Prod.fst ++ (C32_1.L.map Prod.fst))))))))))))) (Nat.shiftLeft (Nat.sub (Nat.pow 2 1553) 1) 1) = true := by decide +kernel

theorem easy {k : ℕ} (h0 : 0 < k) (h1 : k < 1554) (h : k ∉ hard) : SOut c0 (mapOf 19 (hullAt (24 * fc 19) HH k)) := by
  have use16 : ∀ {L}, allH CT16.T 19 HH L = true → k ∈ L.map Prod.fst → SOut c0 (mapOf 19 (hullAt (24 * fc 19) HH k)) := fun {L} a m => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp m
    exact allH_sound c0_lt gr16 CT16.small CT16.ok a p hp
  have use32 : ∀ {L}, allH PT32.T 19 HH L = true → k ∈ L.map Prod.fst → SOut c0 (mapOf 19 (hullAt (24 * fc 19) HH k)) := fun {L} a m => by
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

end N19
end
