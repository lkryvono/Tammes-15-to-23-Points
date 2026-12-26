import N20.GenC00
import N20.GenC01
import N20.GenC02
import N20.GenC03
import N20.GenC04
import N20.GenC05
import N20.GenC06
import N20.GenC07
import N20.GenC08
import N20.GenC09
import N20.GenC10
import N20.GenC11
import N20.GenC12
import N20.GenC13
import N20.GenC14
import N20.GenC15
import N20.GenC16
import N20.GenC17
import N20.GenC18
import N20.GenC19
import N20.GenC20
import N20.GenC21
import N20.GenC22
import N20.GenC23
import N20.GenC24
import N20.GenC25
import N20.GenC26
import N20.GenC27
import N20.GenC28
import N20.GenC29
import N20.GenC30
import N20.GenC31
import N20.GenC32
import N20.GenC33
import N20.GenC34
import N20.GenC35
import N20.GenC36
import N20.GenC37
import N20.GenC38
import N20.GenC39
import N20.GenC40
import N20.GenC41
import N20.GenC42
import N20.GenC43
import N20.GenC44
import N20.GenC45
import N20.GenC46
import N20.GenC47
import N20.GenC48
import N20.GenC49
import N20.GenC50
import N20.GenC51
import N20.GenC52
import N20.GenC53
import N20.GenC54
import N20.GenC55
import N20.GenC56
import N20.GenC57
import N20.GenC58
import N20.GenC59

/-! # All classes with 20 vertices (written by work/C/gen/mk.py) -/

namespace N20
open Tammes.Gen
def classes : List (List ℕ) := [[0, 12, 8, 0], [0, 13, 6, 1], [0, 14, 4, 2], [0, 15, 2, 3], [0, 16, 0, 4], [1, 10, 9, 0], [1, 11, 7, 1], [1, 12, 5, 2], [1, 13, 3, 3], [1, 14, 1, 4], [2, 8, 10, 0], [2, 9, 8, 1], [2, 10, 6, 2], [2, 11, 4, 3], [2, 12, 2, 4], [2, 13, 0, 5], [3, 6, 11, 0], [3, 7, 9, 1], [3, 8, 7, 2], [3, 9, 5, 3], [3, 10, 3, 4], [3, 11, 1, 5], [4, 4, 12, 0], [4, 5, 10, 1], [4, 6, 8, 2], [4, 7, 6, 3], [4, 8, 4, 4], [4, 9, 2, 5], [4, 10, 0, 6], [5, 2, 13, 0], [5, 3, 11, 1], [5, 4, 9, 2], [5, 5, 7, 3], [5, 6, 5, 4], [5, 7, 3, 5], [5, 8, 1, 6], [6, 0, 14, 0], [6, 1, 12, 1], [6, 2, 10, 2], [6, 3, 8, 3], [6, 4, 6, 4], [6, 5, 4, 5], [6, 6, 2, 6], [6, 7, 0, 7], [7, 0, 11, 2], [7, 1, 9, 3], [7, 2, 7, 4], [7, 3, 5, 5], [7, 4, 3, 6], [7, 5, 1, 7], [8, 0, 8, 4], [8, 1, 6, 5], [8, 2, 4, 6], [8, 3, 2, 7], [8, 4, 0, 8], [9, 0, 5, 6], [9, 1, 3, 7], [9, 2, 1, 8], [10, 0, 2, 8], [10, 1, 0, 9]]
theorem classes_found : ∀ N ∈ classes, Found 20 HH nH gV gM N := by
  intro N hN
  simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hN
  rcases hN with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [C00.found, C01.found, C02.found, C03.found, C04.found, C05.found, C06.found, C07.found, C08.found, C09.found, C10.found, C11.found, C12.found, C13.found, C14.found, C15.found, C16.found, C17.found, C18.found, C19.found, C20.found, C21.found, C22.found, C23.found, C24.found, C25.found, C26.found, C27.found, C28.found, C29.found, C30.found, C31.found, C32.found, C33.found, C34.found, C35.found, C36.found, C37.found, C38.found, C39.found, C40.found, C41.found, C42.found, C43.found, C44.found, C45.found, C46.found, C47.found, C48.found, C49.found, C50.found, C51.found, C52.found, C53.found, C54.found, C55.found, C56.found, C57.found, C58.found, C59.found]
theorem classes_all : ∀ a b c d, a + b + c + d = 20 → 2 * a + b = 12 + d → [a, b, c, d] ∈ classes := by
  intro a b c d h1 h2
  have ha : a ≤ 10 := by omega
  have hd : d ≤ 9 := by omega
  obtain rfl : b = 12 + d - 2 * a := by omega
  obtain rfl : c = 20 - a - (12 + d - 2 * a) - d := by omega
  interval_cases a <;> interval_cases d <;> first | (exfalso; omega) | decide
end N20
