import N17.GenC00
import N17.GenC01
import N17.GenC02
import N17.GenC03
import N17.GenC04
import N17.GenC05
import N17.GenC06
import N17.GenC07
import N17.GenC08
import N17.GenC09
import N17.GenC10
import N17.GenC11
import N17.GenC12
import N17.GenC13
import N17.GenC14
import N17.GenC15
import N17.GenC16
import N17.GenC17
import N17.GenC18
import N17.GenC19
import N17.GenC20
import N17.GenC21
import N17.GenC22
import N17.GenC23
import N17.GenC24
import N17.GenC25
import N17.GenC26
import N17.GenC27
import N17.GenC28
import N17.GenC29
import N17.GenC30
import N17.GenC31
import N17.GenC32
import N17.GenC33
import N17.GenC34
import N17.GenC35
import N17.GenC36
import N17.GenC37
import N17.GenC38
import N17.GenC39
import N17.GenC40
import N17.GenC41
import N17.GenC42

/-! # All classes with 17 vertices (written by work/C/gen/mk.py) -/

namespace N17
open Tammes.Gen
def classes : List (List ℕ) := [[0, 12, 5, 0], [0, 13, 3, 1], [0, 14, 1, 2], [1, 10, 6, 0], [1, 11, 4, 1], [1, 12, 2, 2], [1, 13, 0, 3], [2, 8, 7, 0], [2, 9, 5, 1], [2, 10, 3, 2], [2, 11, 1, 3], [3, 6, 8, 0], [3, 7, 6, 1], [3, 8, 4, 2], [3, 9, 2, 3], [3, 10, 0, 4], [4, 4, 9, 0], [4, 5, 7, 1], [4, 6, 5, 2], [4, 7, 3, 3], [4, 8, 1, 4], [5, 2, 10, 0], [5, 3, 8, 1], [5, 4, 6, 2], [5, 5, 4, 3], [5, 6, 2, 4], [5, 7, 0, 5], [6, 0, 11, 0], [6, 1, 9, 1], [6, 2, 7, 2], [6, 3, 5, 3], [6, 4, 3, 4], [6, 5, 1, 5], [7, 0, 8, 2], [7, 1, 6, 3], [7, 2, 4, 4], [7, 3, 2, 5], [7, 4, 0, 6], [8, 0, 5, 4], [8, 1, 3, 5], [8, 2, 1, 6], [9, 0, 2, 6], [9, 1, 0, 7]]
theorem classes_found : ∀ N ∈ classes, Found 17 HH nH gV gM N := by
  intro N hN
  simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hN
  rcases hN with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [C00.found, C01.found, C02.found, C03.found, C04.found, C05.found, C06.found, C07.found, C08.found, C09.found, C10.found, C11.found, C12.found, C13.found, C14.found, C15.found, C16.found, C17.found, C18.found, C19.found, C20.found, C21.found, C22.found, C23.found, C24.found, C25.found, C26.found, C27.found, C28.found, C29.found, C30.found, C31.found, C32.found, C33.found, C34.found, C35.found, C36.found, C37.found, C38.found, C39.found, C40.found, C41.found, C42.found]
theorem classes_all : ∀ a b c d, a + b + c + d = 17 → 2 * a + b = 12 + d → [a, b, c, d] ∈ classes := by
  intro a b c d h1 h2
  have ha : a ≤ 9 := by omega
  have hd : d ≤ 7 := by omega
  obtain rfl : b = 12 + d - 2 * a := by omega
  obtain rfl : c = 17 - a - (12 + d - 2 * a) - d := by omega
  interval_cases a <;> interval_cases d <;> first | (exfalso; omega) | decide
end N17
