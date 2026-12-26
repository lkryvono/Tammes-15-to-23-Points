import N19.GenF0
import N19.GenF1
import N19.GenF2
import N19.GenF3
import N19.GenF4
import N19.GenF5
import N19.GenF6
import N19.GenF7
import N19.GenF8
import N19.GenF9
import N19.GenF10
import N19.GenF11

/-! # All classes with 19 vertices (written by work/C/genw/mkw.py) -/

namespace N19
open Tammes Tammes.Wide
def classes : List (List ℕ) := [[0, 12, 7, 0], [0, 13, 5, 1], [0, 14, 3, 2], [0, 15, 1, 3], [1, 10, 8, 0], [1, 11, 6, 1], [1, 12, 4, 2], [1, 13, 2, 3], [1, 14, 0, 4], [2, 8, 9, 0], [2, 9, 7, 1], [2, 10, 5, 2], [2, 11, 3, 3], [2, 12, 1, 4], [3, 6, 10, 0], [3, 7, 8, 1], [3, 8, 6, 2], [3, 9, 4, 3], [3, 10, 2, 4], [3, 11, 0, 5], [4, 4, 11, 0], [4, 5, 9, 1], [4, 6, 7, 2], [4, 7, 5, 3], [4, 8, 3, 4], [4, 9, 1, 5], [5, 2, 12, 0], [5, 3, 10, 1], [5, 4, 8, 2], [5, 5, 6, 3], [5, 6, 4, 4], [5, 7, 2, 5], [5, 8, 0, 6], [6, 0, 13, 0], [6, 1, 11, 1], [6, 2, 9, 2], [6, 3, 7, 3], [6, 4, 5, 4], [6, 5, 3, 5], [6, 6, 1, 6], [7, 0, 10, 2], [7, 1, 8, 3], [7, 2, 6, 4], [7, 3, 4, 5], [7, 4, 2, 6], [7, 5, 0, 7], [8, 0, 7, 4], [8, 1, 5, 5], [8, 2, 3, 6], [8, 3, 1, 7], [9, 0, 4, 6], [9, 1, 2, 7], [9, 2, 0, 8], [10, 0, 1, 8]]
theorem classes_found : ∀ N ∈ classes, Found4 19 HH nH gV Q N := by
  intro N hN
  simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hN
  rcases hN with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [C00.found, C01.found, C02.found, C03.found, C04.found, C05.found, C06.found, C07.found, C08.found, C09.found, C10.found, C11.found, C12.found, C13.found, C14.found, C15.found, C16.found, C17.found, C18.found, C19.found, C20.found, C21.found, C22.found, C23.found, C24.found, C25.found, C26.found, C27.found, C28.found, C29.found, C30.found, C31.found, C32.found, C33.found, C34.found, C35.found, C36.found, C37.found, C38.found, C39.found, C40.found, C41.found, C42.found, C43.found, C44.found, C45.found, C46.found, C47.found, C48.found, C49.found, C50.found, C51.found, C52.found, C53.found]
theorem classes_all : ∀ a b c d, a + b + c + d = 19 → 2 * a + b = 12 + d → [a, b, c, d] ∈ classes := by
  intro a b c d h1 h2
  have ha : a ≤ 10 := by omega
  have hd : d ≤ 8 := by omega
  obtain rfl : b = 12 + d - 2 * a := by omega
  obtain rfl : c = 19 - a - (12 + d - 2 * a) - d := by omega
  interval_cases a <;> interval_cases d <;> first | (exfalso; omega) | decide
end N19
