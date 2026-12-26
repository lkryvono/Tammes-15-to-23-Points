import N22.GenF0
import N22.GenF1
import N22.GenF2
import N22.GenF3
import N22.GenF4
import N22.GenF5
import N22.GenF6
import N22.GenF7
import N22.GenF8
import N22.GenF9
import N22.GenF10
import N22.GenF11
import N22.GenF12
import N22.GenF13
import N22.GenF14
import N22.GenF15
import N22.GenF16
import N22.GenF17
import N22.GenF18
import N22.GenF19
import N22.GenF20
import N22.GenF21
import N22.GenF22
import N22.GenF23
import N22.GenF24
import N22.GenF25
import N22.GenF26

/-! # All classes with 22 vertices (written by work/C/genw/mkw.py) -/

namespace N22
open Tammes Tammes.Wide
def classes : List (List ℕ) := [[0, 12, 10, 0], [0, 13, 8, 1], [0, 14, 6, 2], [0, 15, 4, 3], [0, 16, 2, 4], [0, 17, 0, 5], [1, 10, 11, 0], [1, 11, 9, 1], [1, 12, 7, 2], [1, 13, 5, 3], [1, 14, 3, 4], [1, 15, 1, 5], [2, 8, 12, 0], [2, 9, 10, 1], [2, 10, 8, 2], [2, 11, 6, 3], [2, 12, 4, 4], [2, 13, 2, 5], [2, 14, 0, 6], [3, 6, 13, 0], [3, 7, 11, 1], [3, 8, 9, 2], [3, 9, 7, 3], [3, 10, 5, 4], [3, 11, 3, 5], [3, 12, 1, 6], [4, 4, 14, 0], [4, 5, 12, 1], [4, 6, 10, 2], [4, 7, 8, 3], [4, 8, 6, 4], [4, 9, 4, 5], [4, 10, 2, 6], [4, 11, 0, 7], [5, 2, 15, 0], [5, 3, 13, 1], [5, 4, 11, 2], [5, 5, 9, 3], [5, 6, 7, 4], [5, 7, 5, 5], [5, 8, 3, 6], [5, 9, 1, 7], [6, 0, 16, 0], [6, 1, 14, 1], [6, 2, 12, 2], [6, 3, 10, 3], [6, 4, 8, 4], [6, 5, 6, 5], [6, 6, 4, 6], [6, 7, 2, 7], [6, 8, 0, 8], [7, 0, 13, 2], [7, 1, 11, 3], [7, 2, 9, 4], [7, 3, 7, 5], [7, 4, 5, 6], [7, 5, 3, 7], [7, 6, 1, 8], [8, 0, 10, 4], [8, 1, 8, 5], [8, 2, 6, 6], [8, 3, 4, 7], [8, 4, 2, 8], [8, 5, 0, 9], [9, 0, 7, 6], [9, 1, 5, 7], [9, 2, 3, 8], [9, 3, 1, 9], [10, 0, 4, 8], [10, 1, 2, 9], [10, 2, 0, 10], [11, 0, 1, 10]]
theorem classes_found : ∀ N ∈ classes, Found4 22 HH nH gV Q N := by
  intro N hN
  simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hN
  rcases hN with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [C00.found, C01.found, C02.found, C03.found, C04.found, C05.found, C06.found, C07.found, C08.found, C09.found, C10.found, C11.found, C12.found, C13.found, C14.found, C15.found, C16.found, C17.found, C18.found, C19.found, C20.found, C21.found, C22.found, C23.found, C24.found, C25.found, C26.found, C27.found, C28.found, C29.found, C30.found, C31.found, C32.found, C33.found, C34.found, C35.found, C36.found, C37.found, C38.found, C39.found, C40.found, C41.found, C42.found, C43.found, C44.found, C45.found, C46.found, C47.found, C48.found, C49.found, C50.found, C51.found, C52.found, C53.found, C54.found, C55.found, C56.found, C57.found, C58.found, C59.found, C60.found, C61.found, C62.found, C63.found, C64.found, C65.found, C66.found, C67.found, C68.found, C69.found, C70.found, C71.found]
theorem classes_all : ∀ a b c d, a + b + c + d = 22 → 2 * a + b = 12 + d → [a, b, c, d] ∈ classes := by
  intro a b c d h1 h2
  have ha : a ≤ 11 := by omega
  have hd : d ≤ 10 := by omega
  obtain rfl : b = 12 + d - 2 * a := by omega
  obtain rfl : c = 22 - a - (12 + d - 2 * a) - d := by omega
  interval_cases a <;> interval_cases d <;> first | (exfalso; omega) | decide
end N22
