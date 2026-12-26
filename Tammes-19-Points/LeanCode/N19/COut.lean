import N19.CEasy
import N19.CO16_0
import N19.CO32_1
import N19.CO32_2
import N19.CO32_3
import N19.CO32_4
import N19.CO32_5
import N19.CO32_6
import N19.CO32_7
import N19.CO32_8
import N19.CO32_9
import N19.CO32_10
import N19.CO32_11
import N19.CO32_12
import N19.CO32m69
import N19.CO32m277
import N19.CO32m631
import N19.CO32m635
import N19.CO32m969
import N19.CO32m1004
import N19.CO32m1007
import N19.CO32m1249
import N19.CO32m1253
import N19.CO64_22
import N19.CO64m228
import N19.CO64m230
import N19.CO64m276
import N19.CO64m314
import N19.CO64m317
import N19.CO64m609
import N19.CO64m612
import N19.CO64m632
import N19.CO64m633
import N19.CO64m1003
import N19.CO64m1008
import N19.CO64m1119
import N19.CO64m1121
import N19.CO64m1123
import N19.CO64m1169
import N19.CO64m1185
import N19.CO64m1186
import N19.CO64m1251
import N19.CO64m1257
import N19.CO64m1258
import N19.CO64m1259
import N19.KE1261
import N19.KE1262

/-! # All triangulations of `N19.left` are excluded (worker F, written by work/F/lp/case2.py) -/

noncomputable section
namespace N19
open Tammes Tammes.CertK Tammes.Gen

set_option maxRecDepth 100000 in
theorem hard_out : ∀ k ∈ hard, SOut c0 (mapOf 19 (hullAt (24 * fc 19) HH k)) := by
  unfold hard
  simp only [List.forall_mem_cons]
  exact ⟨out6, out27, out32, out34, out36, out38, out41, out42, out44, out45, out48, out49, out51, out52, out55, out56, out61, out62, out69, out76, out79, out85, out88, out151, out188, out190, out228, out229, out230, out234, out236, out237, out243, out244, out252, out254, out255, out268, out270, out275, out276, out277, out293, out296, out297, out302, out312, out314, out315, out317, out318, out380, out529, out603, out605, out609, out610, out612, out613, out614, out615, out617, out619, out621, out624, out627, out628, out629, out630, out631, out632, out633, out634, out635, out636, out638, out639, out667, out689, out711, out716, out740, out743, out745, out747, out750, out755, out759, out760, out769, out786, out788, out790, out801, out819, out850, out859, out861, out893, out902, out905, out955, out969, out973, out986, out987, out989, out990, out993, out995, out998, out1003, out1004, out1007, out1008, out1024, out1059, out1065, out1088, out1110, out1111, out1116, out1119, out1120, out1121, out1122, out1123, out1127, out1129, out1130, out1131, out1132, out1139, out1143, out1144, out1165, out1167, out1169, out1170, out1180, out1183, out1184, out1185, out1186, out1187, out1192, out1209, out1212, out1222, out1225, out1229, out1234, out1240, out1245, out1246, out1248, out1249, out1250, out1251, out1252, out1253, out1254, out1256, out1257, out1258, out1259, out1260, out1261, out1262, out1288, out1307, out1308, out1311, out1314, out1331, out1333, out1368, out1391, out1411, out1530, out1531, fun _ h => absurd h List.not_mem_nil⟩

theorem out : ∀ l ∈ left, SOut c0 l := by
  intro l hl
  obtain ⟨i, hi, rfl⟩ := mem_mapsFrom.mp hl
  by_cases h : 1 + i ∈ hard
  · exact hard_out _ h
  · exact easy (by omega) (by omega) h

end N19
end
