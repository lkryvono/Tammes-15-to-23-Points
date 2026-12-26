import N21.GenF0
import N21.GenF1
import N21.GenF2
import N21.GenF3
import N21.GenF4
import N21.GenF5
import N21.GenF6
import N21.GenF7
import N21.GenF8
import N21.GenF9
import N21.GenF10
import N21.GenF11
import N21.GenF12
import N21.GenF13
import N21.GenF14
import N21.GenF15
import N21.GenF16
import N21.GenF17

/-! # All classes with 21 vertices (written by work/C/genw/mkw.py) -/

namespace N21
open Tammes Tammes.Wide
def classes : List (List ℕ) := [[0, 12, 9, 0], [0, 13, 7, 1], [0, 14, 5, 2], [0, 15, 3, 3], [0, 16, 1, 4], [1, 10, 10, 0], [1, 11, 8, 1], [1, 12, 6, 2], [1, 13, 4, 3], [1, 14, 2, 4], [1, 15, 0, 5], [2, 8, 11, 0], [2, 9, 9, 1], [2, 10, 7, 2], [2, 11, 5, 3], [2, 12, 3, 4], [2, 13, 1, 5], [3, 6, 12, 0], [3, 7, 10, 1], [3, 8, 8, 2], [3, 9, 6, 3], [3, 10, 4, 4], [3, 11, 2, 5], [3, 12, 0, 6], [4, 4, 13, 0], [4, 5, 11, 1], [4, 6, 9, 2], [4, 7, 7, 3], [4, 8, 5, 4], [4, 9, 3, 5], [4, 10, 1, 6], [5, 2, 14, 0], [5, 3, 12, 1], [5, 4, 10, 2], [5, 5, 8, 3], [5, 6, 6, 4], [5, 7, 4, 5], [5, 8, 2, 6], [5, 9, 0, 7], [6, 0, 15, 0], [6, 1, 13, 1], [6, 2, 11, 2], [6, 3, 9, 3], [6, 4, 7, 4], [6, 5, 5, 5], [6, 6, 3, 6], [6, 7, 1, 7], [7, 0, 12, 2], [7, 1, 10, 3], [7, 2, 8, 4], [7, 3, 6, 5], [7, 4, 4, 6], [7, 5, 2, 7], [7, 6, 0, 8], [8, 0, 9, 4], [8, 1, 7, 5], [8, 2, 5, 6], [8, 3, 3, 7], [8, 4, 1, 8], [9, 0, 6, 6], [9, 1, 4, 7], [9, 2, 2, 8], [9, 3, 0, 9], [10, 0, 3, 8], [10, 1, 1, 9], [11, 0, 0, 10]]
theorem classes_found : ∀ N ∈ classes, Found4 21 HH nH gV Q N := by
  intro N hN
  simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hN
  rcases hN with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [C00.found, C01.found, C02.found, C03.found, C04.found, C05.found, C06.found, C07.found, C08.found, C09.found, C10.found, C11.found, C12.found, C13.found, C14.found, C15.found, C16.found, C17.found, C18.found, C19.found, C20.found, C21.found, C22.found, C23.found, C24.found, C25.found, C26.found, C27.found, C28.found, C29.found, C30.found, C31.found, C32.found, C33.found, C34.found, C35.found, C36.found, C37.found, C38.found, C39.found, C40.found, C41.found, C42.found, C43.found, C44.found, C45.found, C46.found, C47.found, C48.found, C49.found, C50.found, C51.found, C52.found, C53.found, C54.found, C55.found, C56.found, C57.found, C58.found, C59.found, C60.found, C61.found, C62.found, C63.found, C64.found, C65.found]
theorem classes_all : ∀ a b c d, a + b + c + d = 21 → 2 * a + b = 12 + d → [a, b, c, d] ∈ classes := by
  intro a b c d h1 h2
  have ha : a ≤ 11 := by omega
  have hd : d ≤ 10 := by omega
  obtain rfl : b = 12 + d - 2 * a := by omega
  obtain rfl : c = 21 - a - (12 + d - 2 * a) - d := by omega
  interval_cases a <;> interval_cases d <;> first | (exfalso; omega) | decide
end N21
