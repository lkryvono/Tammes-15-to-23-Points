import N23.GenF0
import N23.GenF1
import N23.GenF2
import N23.GenF3
import N23.GenF4
import N23.GenF5
import N23.GenF6
import N23.GenF7
import N23.GenF8
import N23.GenF9
import N23.GenF10
import N23.GenF11
import N23.GenF12
import N23.GenF13
import N23.GenF14
import N23.GenF15
import N23.GenF16
import N23.GenF17
import N23.GenF18
import N23.GenF19
import N23.GenF20
import N23.GenF21
import N23.GenF22
import N23.GenF23
import N23.GenF24
import N23.GenF25
import N23.GenF26
import N23.GenF27
import N23.GenF28
import N23.GenF29
import N23.GenF30
import N23.GenF31
import N23.GenF32
import N23.GenF33

/-! # All classes with 23 vertices (written by work/C/genw/mkw.py) -/

namespace N23
open Tammes Tammes.Wide
def classes : List (List ℕ) := [[0, 12, 11, 0], [0, 13, 9, 1], [0, 14, 7, 2], [0, 15, 5, 3], [0, 16, 3, 4], [0, 17, 1, 5], [1, 10, 12, 0], [1, 11, 10, 1], [1, 12, 8, 2], [1, 13, 6, 3], [1, 14, 4, 4], [1, 15, 2, 5], [1, 16, 0, 6], [2, 8, 13, 0], [2, 9, 11, 1], [2, 10, 9, 2], [2, 11, 7, 3], [2, 12, 5, 4], [2, 13, 3, 5], [2, 14, 1, 6], [3, 6, 14, 0], [3, 7, 12, 1], [3, 8, 10, 2], [3, 9, 8, 3], [3, 10, 6, 4], [3, 11, 4, 5], [3, 12, 2, 6], [3, 13, 0, 7], [4, 4, 15, 0], [4, 5, 13, 1], [4, 6, 11, 2], [4, 7, 9, 3], [4, 8, 7, 4], [4, 9, 5, 5], [4, 10, 3, 6], [4, 11, 1, 7], [5, 2, 16, 0], [5, 3, 14, 1], [5, 4, 12, 2], [5, 5, 10, 3], [5, 6, 8, 4], [5, 7, 6, 5], [5, 8, 4, 6], [5, 9, 2, 7], [5, 10, 0, 8], [6, 0, 17, 0], [6, 1, 15, 1], [6, 2, 13, 2], [6, 3, 11, 3], [6, 4, 9, 4], [6, 5, 7, 5], [6, 6, 5, 6], [6, 7, 3, 7], [6, 8, 1, 8], [7, 0, 14, 2], [7, 1, 12, 3], [7, 2, 10, 4], [7, 3, 8, 5], [7, 4, 6, 6], [7, 5, 4, 7], [7, 6, 2, 8], [7, 7, 0, 9], [8, 0, 11, 4], [8, 1, 9, 5], [8, 2, 7, 6], [8, 3, 5, 7], [8, 4, 3, 8], [8, 5, 1, 9], [9, 0, 8, 6], [9, 1, 6, 7], [9, 2, 4, 8], [9, 3, 2, 9], [9, 4, 0, 10], [10, 0, 5, 8], [10, 1, 3, 9], [10, 2, 1, 10], [11, 0, 2, 10], [11, 1, 0, 11]]
theorem classes_found : ∀ N ∈ classes, Found4 23 HH nH gV Q N := by
  intro N hN
  simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hN
  rcases hN with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [C00.found, C01.found, C02.found, C03.found, C04.found, C05.found, C06.found, C07.found, C08.found, C09.found, C10.found, C11.found, C12.found, C13.found, C14.found, C15.found, C16.found, C17.found, C18.found, C19.found, C20.found, C21.found, C22.found, C23.found, C24.found, C25.found, C26.found, C27.found, C28.found, C29.found, C30.found, C31.found, C32.found, C33.found, C34.found, C35.found, C36.found, C37.found, C38.found, C39.found, C40.found, C41.found, C42.found, C43.found, C44.found, C45.found, C46.found, C47.found, C48.found, C49.found, C50.found, C51.found, C52.found, C53.found, C54.found, C55.found, C56.found, C57.found, C58.found, C59.found, C60.found, C61.found, C62.found, C63.found, C64.found, C65.found, C66.found, C67.found, C68.found, C69.found, C70.found, C71.found, C72.found, C73.found, C74.found, C75.found, C76.found, C77.found]
theorem classes_all : ∀ a b c d, a + b + c + d = 23 → 2 * a + b = 12 + d → [a, b, c, d] ∈ classes := by
  intro a b c d h1 h2
  have ha : a ≤ 11 := by omega
  have hd : d ≤ 11 := by omega
  obtain rfl : b = 12 + d - 2 * a := by omega
  obtain rfl : c = 23 - a - (12 + d - 2 * a) - d := by omega
  interval_cases a <;> interval_cases d <;> first | (exfalso; omega) | decide
end N23
