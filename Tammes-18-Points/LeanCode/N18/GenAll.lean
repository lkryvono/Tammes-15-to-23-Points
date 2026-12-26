import N18.GenC00
import N18.GenC01
import N18.GenC02
import N18.GenC03
import N18.GenC04
import N18.GenC05
import N18.GenC06
import N18.GenC07
import N18.GenC08
import N18.GenC09
import N18.GenC10
import N18.GenC11
import N18.GenC12
import N18.GenC13
import N18.GenC14
import N18.GenC15
import N18.GenC16
import N18.GenC17
import N18.GenC18
import N18.GenC19
import N18.GenC20
import N18.GenC21
import N18.GenC22
import N18.GenC23
import N18.GenC24
import N18.GenC25
import N18.GenC26
import N18.GenC27
import N18.GenC28
import N18.GenC29
import N18.GenC30
import N18.GenC31
import N18.GenC32
import N18.GenC33
import N18.GenC34
import N18.GenC35
import N18.GenC36
import N18.GenC37
import N18.GenC38
import N18.GenC39
import N18.GenC40
import N18.GenC41
import N18.GenC42
import N18.GenC43
import N18.GenC44
import N18.GenC45
import N18.GenC46
import N18.GenC47
import N18.GenC48

/-! # All classes with 18 vertices (written by work/C/gen/mk.py) -/

namespace N18
open Tammes.Gen
def classes : List (List ℕ) := [[0, 12, 6, 0], [0, 13, 4, 1], [0, 14, 2, 2], [0, 15, 0, 3], [1, 10, 7, 0], [1, 11, 5, 1], [1, 12, 3, 2], [1, 13, 1, 3], [2, 8, 8, 0], [2, 9, 6, 1], [2, 10, 4, 2], [2, 11, 2, 3], [2, 12, 0, 4], [3, 6, 9, 0], [3, 7, 7, 1], [3, 8, 5, 2], [3, 9, 3, 3], [3, 10, 1, 4], [4, 4, 10, 0], [4, 5, 8, 1], [4, 6, 6, 2], [4, 7, 4, 3], [4, 8, 2, 4], [4, 9, 0, 5], [5, 2, 11, 0], [5, 3, 9, 1], [5, 4, 7, 2], [5, 5, 5, 3], [5, 6, 3, 4], [5, 7, 1, 5], [6, 0, 12, 0], [6, 1, 10, 1], [6, 2, 8, 2], [6, 3, 6, 3], [6, 4, 4, 4], [6, 5, 2, 5], [6, 6, 0, 6], [7, 0, 9, 2], [7, 1, 7, 3], [7, 2, 5, 4], [7, 3, 3, 5], [7, 4, 1, 6], [8, 0, 6, 4], [8, 1, 4, 5], [8, 2, 2, 6], [8, 3, 0, 7], [9, 0, 3, 6], [9, 1, 1, 7], [10, 0, 0, 8]]
theorem classes_found : ∀ N ∈ classes, Found 18 HH nH gV gM N := by
  intro N hN
  simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hN
  rcases hN with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [C00.found, C01.found, C02.found, C03.found, C04.found, C05.found, C06.found, C07.found, C08.found, C09.found, C10.found, C11.found, C12.found, C13.found, C14.found, C15.found, C16.found, C17.found, C18.found, C19.found, C20.found, C21.found, C22.found, C23.found, C24.found, C25.found, C26.found, C27.found, C28.found, C29.found, C30.found, C31.found, C32.found, C33.found, C34.found, C35.found, C36.found, C37.found, C38.found, C39.found, C40.found, C41.found, C42.found, C43.found, C44.found, C45.found, C46.found, C47.found, C48.found]
theorem classes_all : ∀ a b c d, a + b + c + d = 18 → 2 * a + b = 12 + d → [a, b, c, d] ∈ classes := by
  intro a b c d h1 h2
  have ha : a ≤ 10 := by omega
  have hd : d ≤ 8 := by omega
  obtain rfl : b = 12 + d - 2 * a := by omega
  obtain rfl : c = 18 - a - (12 + d - 2 * a) - d := by omega
  interval_cases a <;> interval_cases d <;> first | (exfalso; omega) | decide
end N18
