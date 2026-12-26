import N21.CEasy
import N21.CO16_0
import N21.CO32_1
import N21.CO32_10
import N21.CO32_11
import N21.CO32_12
import N21.CO32_13
import N21.CO32_14
import N21.CO32_15
import N21.CO32_16
import N21.CO32_2
import N21.CO32_3
import N21.CO32_4
import N21.CO32_5
import N21.CO32_6
import N21.CO32_7
import N21.CO32_8
import N21.CO32_9
import N21.CO32m1234
import N21.CO32m1339
import N21.CO32m1809
import N21.CO32m243
import N21.CO32m376
import N21.CO64m1826
import N21.CO64m1835
import N21.CO64m226
import N21.CO64m836
import N21.CO64m838
import N21.KE378
import N21.KE837
import N21.KE839
import N21.KE841
import N21.KE1130
import N21.KE1412
import N21.KE1413
import N21.KE1617
import N21.KE1618
import N21.KE1905
import N21.KE1907

/-! # All triangulations of `N21.left` are excluded (generator of worker F, work/F/lp/case2.py, and work/E/blk/join.py) -/

noncomputable section
namespace N21
open Tammes Tammes.CertK Tammes.Gen

set_option maxRecDepth 100000 in
theorem hard_out : ∀ k ∈ hard, SOut c0 (mapOf 21 (hullAt (24 * fc 21) HH k)) := by
  unfold hard
  simp only [List.forall_mem_cons]
  exact ⟨out110, out168, out202, out203, out217, out226, out234, out235, out236, out238, out241, out242, out243, out250, out251, out254, out292, out294, out324, out325, out330, out332, out338, out339, out345, out355, out360, out365, out370, out372, out373, out375, out376, out377, out378, out380, out381, out388, out392, out393, out403, out446, out516, out537, out620, out680, out729, out730, out756, out774, out781, out782, out785, out790, out791, out800, out805, out813, out819, out820, out829, out834, out835, out836, out837, out838, out839, out840, out841, out857, out861, out1029, out1033, out1054, out1056, out1057, out1062, out1068, out1117, out1118, out1125, out1130, out1138, out1195, out1207, out1211, out1226, out1227, out1229, out1234, out1241, out1265, out1307, out1309, out1317, out1324, out1332, out1334, out1336, out1338, out1339, out1340, out1342, out1352, out1357, out1360, out1361, out1374, out1387, out1391, out1392, out1394, out1397, out1399, out1403, out1406, out1412, out1413, out1419, out1435, out1437, out1542, out1612, out1616, out1617, out1618, out1639, out1641, out1651, out1691, out1728, out1749, out1753, out1770, out1771, out1777, out1779, out1782, out1790, out1791, out1794, out1801, out1805, out1809, out1813, out1817, out1818, out1819, out1820, out1824, out1825, out1826, out1827, out1828, out1830, out1831, out1832, out1835, out1836, out1839, out1848, out1852, out1902, out1904, out1905, out1907, fun _ h => absurd h List.not_mem_nil⟩

theorem out : ∀ l ∈ left, SOut c0 l := by
  intro l hl
  obtain ⟨i, hi, rfl⟩ := mem_mapsFrom.mp hl
  by_cases h : 1 + i ∈ hard
  · exact hard_out _ h
  · exact easy (by omega) (by omega) h

end N21
end
#print axioms N21.out
