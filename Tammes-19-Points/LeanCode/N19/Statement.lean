import Tammes.Model

/-! # The theorem for 19 points

The rational point table is `upstream/19/data/best.txt`, rounded to 12 decimals (Table 1 of the paper).

One point, number 12, is not fixed: it can be moved a little without coming too close to another point. The other 18 points form the
rigid core. -/

namespace N19
open Tammes
open scoped RealInnerProductSpace

/-- Rounded coordinates, unit `10⁻¹²`. -/
def table : Fin 19 → Fin 3 → ℤ := ![
  ![585307065339, 503481035163, 635548964672], ![-679266527880, -54097179762, 731895128583], ![23804588002, 832907655238, -552899791495],
  ![705589564396, 694478569296, -140864769915], ![165917313865, -621143325953, -765932381862], ![-634580749950, 379280904591, -673389387506],
  ![-990802819719, 134935610947, 10107093365], ![703788566052, -690683882422, -166245086717], ![-200643456704, 680156737334, 705073766312],
  ![-567217259895, 823567325109, -1200454518], ![75770724171, 151791415928, -985504014913], ![-612780879142, -428925423782, -663718746903],
  ![-50126934596, -996246799773, -70566311866], ![777576705368, -31073670912, -628019819946], ![84003713012, -18364346950, 996296204430],
  ![-764910562086, -635853847546, 102964637478], ![583965997196, -527945363540, 616650149789], ![988354456129, -4072261938, 152114712412],
  ![-202444455049, -705005714384, 679693449509]]

/-- `X` with the point `y` in place of the point number 12: the core of `X` and another point -/
def fill (X : Fin 19 → V) (y : V) : Fin 19 → V := fun i => if i = 12 then y else X i

/-- There is a configuration `X` of 19 unit vectors with largest inner product `c`; `c` lies in an interval of length `2·10⁻¹³`, the coordinates of
`X` are known up to `10⁻¹¹`, exactly 34 pairs have the inner product `c`, and none of these pairs contains the point number 12. The configurations
of 19 unit vectors whose inner products are at most `c` are, up to isometries and the numbering, exactly the following: the 18 points of `X` other
than number 12 (the core), together with a unit vector `y` whose inner products with the points of the core are at most `c`. All of them contain the
34 pairs with inner product `c`; in particular no 19 points have a larger least angle. -/
def Tammes19 : Prop := ∃ (c : ℝ) (X : Fin 19 → V),
  (673116887559951 / 10 ^ 15 : ℝ) ≤ c ∧ c ≤ (673116887560151 / 10 ^ 15 : ℝ) ∧
  Sep c X ∧ (∀ i m, |X i m - (table i m : ℝ) / 10 ^ 12| < 1 / 10 ^ 11) ∧
  {p : Fin 19 × Fin 19 | p.1 < p.2 ∧ ⟪X p.1, X p.2⟫ = c}.ncard = 34 ∧
  (∀ i, i ≠ 12 → ⟪X 12, X i⟫ < c) ∧
  ∀ Y : Fin 19 → V, Sep c Y ↔ ∃ y : V, ‖y‖ = 1 ∧ (∀ i, i ≠ 12 → ⟪y, X i⟫ ≤ c) ∧ Congruent Y (fill X y)

end N19
