import N16.GenC00
import N16.GenC01
import N16.GenC02
import N16.GenC03
import N16.GenC04
import N16.GenC05
import N16.GenC06
import N16.GenC07
import N16.GenC08
import N16.GenC09
import N16.GenC10
import N16.GenC11
import N16.GenC12
import N16.GenC13
import N16.GenC14
import N16.GenC15
import N16.GenC16
import N16.GenC17
import N16.GenC18
import N16.GenC19
import N16.GenC20
import N16.GenC21
import N16.GenC22
import N16.GenC23
import N16.GenC24
import N16.GenC25
import N16.GenC26
import N16.GenC27
import N16.GenC28
import N16.GenC29
import N16.GenC30
import N16.GenC31
import N16.GenC32
import N16.GenC33
import N16.GenC34
import N16.GenC35
import N16.GenC36
import N16.GenC37

/-! # All classes with 16 vertices (written by work/C/gen/mk.py) -/

namespace N16
open Tammes.Gen
def classes : List (List ℕ) := [[0, 12, 4, 0], [0, 13, 2, 1], [0, 14, 0, 2], [1, 10, 5, 0], [1, 11, 3, 1], [1, 12, 1, 2], [2, 8, 6, 0], [2, 9, 4, 1], [2, 10, 2, 2], [2, 11, 0, 3], [3, 6, 7, 0], [3, 7, 5, 1], [3, 8, 3, 2], [3, 9, 1, 3], [4, 4, 8, 0], [4, 5, 6, 1], [4, 6, 4, 2], [4, 7, 2, 3], [4, 8, 0, 4], [5, 2, 9, 0], [5, 3, 7, 1], [5, 4, 5, 2], [5, 5, 3, 3], [5, 6, 1, 4], [6, 0, 10, 0], [6, 1, 8, 1], [6, 2, 6, 2], [6, 3, 4, 3], [6, 4, 2, 4], [6, 5, 0, 5], [7, 0, 7, 2], [7, 1, 5, 3], [7, 2, 3, 4], [7, 3, 1, 5], [8, 0, 4, 4], [8, 1, 2, 5], [8, 2, 0, 6], [9, 0, 1, 6]]
theorem classes_found : ∀ N ∈ classes, Found 16 HH nH gV gM N := by
  intro N hN
  simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hN
  rcases hN with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [C00.found, C01.found, C02.found, C03.found, C04.found, C05.found, C06.found, C07.found, C08.found, C09.found, C10.found, C11.found, C12.found, C13.found, C14.found, C15.found, C16.found, C17.found, C18.found, C19.found, C20.found, C21.found, C22.found, C23.found, C24.found, C25.found, C26.found, C27.found, C28.found, C29.found, C30.found, C31.found, C32.found, C33.found, C34.found, C35.found, C36.found, C37.found]
theorem classes_all : ∀ a b c d, a + b + c + d = 16 → 2 * a + b = 12 + d → [a, b, c, d] ∈ classes := by
  intro a b c d h1 h2
  have ha : a ≤ 9 := by omega
  have hd : d ≤ 6 := by omega
  obtain rfl : b = 12 + d - 2 * a := by omega
  obtain rfl : c = 16 - a - (12 + d - 2 * a) - d := by omega
  interval_cases a <;> interval_cases d <;> first | (exfalso; omega) | decide
end N16
