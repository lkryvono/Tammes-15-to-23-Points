import Tammes.CertHull
import Tammes.CertCover
import Tammes.MainGrid
import N21.COne
import N21.C16_0
import N21.C16_1
import N21.C16_2
import N21.C16_3
import N21.C16_4
import N21.C16_5
import N21.C16_6
import N21.C16_7
import N21.C16_8
import N21.C16_9
import N21.C16_10
import N21.C32_0
import N21.C32_1
import N21.C32_2

/-! # The triangulations with one certificate each (worker F, written by work/F/lp/case2.py) -/

noncomputable section
namespace N21
open Tammes Tammes.CertK Tammes.Gen

theorem gr16 : Grid c0 17 T16.rows := T16.cov.grid (by norm_num)
theorem gr32 : Grid c0 33 T32.rows := T32.cov.grid (by norm_num)

/-- the maps that need several certificates -/
def hard : List ℕ := [110, 168, 202, 203, 217, 226, 234, 235, 236, 238, 241, 242, 243, 250, 251, 254, 292, 294, 324, 325, 330, 332, 338, 339, 345, 355, 360, 365, 370, 372, 373, 375, 376, 377, 378, 380, 381, 388, 392, 393, 403, 446, 516, 537, 620, 680, 729, 730, 756, 774, 781, 782, 785, 790, 791, 800, 805, 813, 819, 820, 829, 834, 835, 836, 837, 838, 839, 840, 841, 857, 861, 1029, 1033, 1054, 1056, 1057, 1062, 1068, 1117, 1118, 1125, 1130, 1138, 1195, 1207, 1211, 1226, 1227, 1229, 1234, 1241, 1265, 1307, 1309, 1317, 1324, 1332, 1334, 1336, 1338, 1339, 1340, 1342, 1352, 1357, 1360, 1361, 1374, 1387, 1391, 1392, 1394, 1397, 1399, 1403, 1406, 1412, 1413, 1419, 1435, 1437, 1542, 1612, 1616, 1617, 1618, 1639, 1641, 1651, 1691, 1728, 1749, 1753, 1770, 1771, 1777, 1779, 1782, 1790, 1791, 1794, 1801, 1805, 1809, 1813, 1817, 1818, 1819, 1820, 1824, 1825, 1826, 1827, 1828, 1830, 1831, 1832, 1835, 1836, 1839, 1848, 1852, 1902, 1904, 1905, 1907]
theorem all_in : Nat.beq (bits (hard ++ (C16_0.L.map Prod.fst ++ (C16_1.L.map Prod.fst ++ (C16_2.L.map Prod.fst ++ (C16_3.L.map Prod.fst ++ (C16_4.L.map Prod.fst ++ (C16_5.L.map Prod.fst ++ (C16_6.L.map Prod.fst ++ (C16_7.L.map Prod.fst ++ (C16_8.L.map Prod.fst ++ (C16_9.L.map Prod.fst ++ (C16_10.L.map Prod.fst ++ (C32_0.L.map Prod.fst ++ (C32_1.L.map Prod.fst ++ (C32_2.L.map Prod.fst)))))))))))))))) (Nat.shiftLeft (Nat.sub (Nat.pow 2 1933) 1) 1) = true := by decide +kernel

theorem easy {k : ℕ} (h0 : 0 < k) (h1 : k < 1934) (h : k ∉ hard) : SOut c0 (mapOf 21 (hullAt (24 * fc 21) HH k)) := by
  have use16 : ∀ {L}, allH CT16.T 21 HH L = true → k ∈ L.map Prod.fst → SOut c0 (mapOf 21 (hullAt (24 * fc 21) HH k)) := fun {L} a m => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp m
    exact allH_sound c0_lt gr16 CT16.small CT16.ok a p hp
  have use32 : ∀ {L}, allH PT32.T 21 HH L = true → k ∈ L.map Prod.fst → SOut c0 (mapOf 21 (hullAt (24 * fc 21) HH k)) := fun {L} a m => by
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
  · exact use32 C32_0.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use32 C32_1.acc c
  exact use32 C32_2.acc c

end N21
end
