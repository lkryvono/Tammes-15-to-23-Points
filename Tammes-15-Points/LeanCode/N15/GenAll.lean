import N15.GenC00
import N15.GenC01
import N15.GenC02
import N15.GenC03
import N15.GenC04
import N15.GenC05
import N15.GenC06
import N15.GenC07
import N15.GenC08
import N15.GenC09
import N15.GenC10
import N15.GenC11
import N15.GenC12
import N15.GenC13
import N15.GenC14
import N15.GenC15
import N15.GenC16
import N15.GenC17
import N15.GenC18
import N15.GenC19
import N15.GenC20
import N15.GenC21
import N15.GenC22
import N15.GenC23
import N15.GenC24
import N15.GenC25
import N15.GenC26
import N15.GenC27
import N15.GenC28
import N15.GenC29
import N15.GenC30
import N15.GenC31
import N15.GenC32

/-! # All classes with 15 vertices (written by work/C/gen/mk.py) -/

namespace N15
open Tammes.Gen
def classes : List (List ℕ) := [[0, 12, 3, 0], [0, 13, 1, 1], [1, 10, 4, 0], [1, 11, 2, 1], [1, 12, 0, 2], [2, 8, 5, 0], [2, 9, 3, 1], [2, 10, 1, 2], [3, 6, 6, 0], [3, 7, 4, 1], [3, 8, 2, 2], [3, 9, 0, 3], [4, 4, 7, 0], [4, 5, 5, 1], [4, 6, 3, 2], [4, 7, 1, 3], [5, 2, 8, 0], [5, 3, 6, 1], [5, 4, 4, 2], [5, 5, 2, 3], [5, 6, 0, 4], [6, 0, 9, 0], [6, 1, 7, 1], [6, 2, 5, 2], [6, 3, 3, 3], [6, 4, 1, 4], [7, 0, 6, 2], [7, 1, 4, 3], [7, 2, 2, 4], [7, 3, 0, 5], [8, 0, 3, 4], [8, 1, 1, 5], [9, 0, 0, 6]]
theorem classes_found : ∀ N ∈ classes, Found 15 HH nH gV gM N := by
  intro N hN
  simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hN
  rcases hN with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [C00.found, C01.found, C02.found, C03.found, C04.found, C05.found, C06.found, C07.found, C08.found, C09.found, C10.found, C11.found, C12.found, C13.found, C14.found, C15.found, C16.found, C17.found, C18.found, C19.found, C20.found, C21.found, C22.found, C23.found, C24.found, C25.found, C26.found, C27.found, C28.found, C29.found, C30.found, C31.found, C32.found]
theorem classes_all : ∀ a b c d, a + b + c + d = 15 → 2 * a + b = 12 + d → [a, b, c, d] ∈ classes := by
  intro a b c d h1 h2
  have ha : a ≤ 9 := by omega
  have hd : d ≤ 6 := by omega
  obtain rfl : b = 12 + d - 2 * a := by omega
  obtain rfl : c = 15 - a - (12 + d - 2 * a) - d := by omega
  interval_cases a <;> interval_cases d <;> first | (exfalso; omega) | decide
end N15
