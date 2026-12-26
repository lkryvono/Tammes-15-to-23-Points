import Tammes.Model

/-! # The theorem for 23 points

The rational point table is `upstream/23/data/best.txt`, rounded to 12 decimals (Table 1 of the paper).

One point, number 20, is not fixed: it can be moved a little without coming too close to another point. The other 22 points form the
rigid core. -/

namespace N23
open Tammes
open scoped RealInnerProductSpace

/-- Rounded coordinates, unit `10⁻¹²`. -/
def table : Fin 23 → Fin 3 → ℤ := ![
  ![-16583313254, -997467996460, 69156270570], ![764616638283, 441156883648, -469831885328], ![925537100363, -259400770012, -275848357559],
  ![-748862847891, -76140895172, -658336539417], ![-590706859957, 633802145809, -499359835758], ![-707197163278, -3940822383, 707005404626],
  ![-162267263826, -489448457121, -856801927468], ![421557773932, -765403573326, -486257558477], ![-239839475885, 968597826969, 65538350586],
  ![930240296254, 278954016602, 238406476100], ![-981145531427, -189098305564, 39940918783], ![-587156085765, -685019231817, 431272979665],
  ![-304464984034, 622084519111, 721326503450], ![792332248669, -425016381520, 437687883267], ![488038007780, -127007033686, -863532348182],
  ![128284333758, 816168001723, -563394109550], ![432578574647, 518158653889, 737826121899], ![-148193508743, 248116783786, -957327919560],
  ![-608813028351, -729558126585, -311595308764], ![151266801044, -677277171215, 720009713999], ![-826277104677, 527009337678, 198814748666],
  ![497097504232, 863849832918, 81593734151], ![-22649437876, -9569286522, 999697670158]]

/-- `X` with the point `y` in place of the point number 20: the core of `X` and another point -/
def fill (X : Fin 23 → V) (y : V) : Fin 23 → V := fun i => if i = 20 then y else X i

/-- There is a configuration `X` of 23 unit vectors with largest inner product `c`; `c` lies in an interval of length `2·10⁻¹³`, the coordinates of
`X` are known up to `10⁻¹¹`, exactly 43 pairs have the inner product `c`, and none of these pairs contains the point number 20. The configurations
of 23 unit vectors whose inner products are at most `c` are, up to isometries and the numbering, exactly the following: the 22 points of `X` other
than number 20 (the core), together with a unit vector `y` whose inner products with the points of the core are at most `c`. All of them contain the
43 pairs with inner product `c`; in particular no 23 points have a larger least angle. -/
def Tammes23 : Prop := ∃ (c : ℝ) (X : Fin 23 → V),
  (722846984868300 / 10 ^ 15 : ℝ) ≤ c ∧ c ≤ (722846984868500 / 10 ^ 15 : ℝ) ∧
  Sep c X ∧ (∀ i m, |X i m - (table i m : ℝ) / 10 ^ 12| < 1 / 10 ^ 11) ∧
  {p : Fin 23 × Fin 23 | p.1 < p.2 ∧ ⟪X p.1, X p.2⟫ = c}.ncard = 43 ∧
  (∀ i, i ≠ 20 → ⟪X 20, X i⟫ < c) ∧
  ∀ Y : Fin 23 → V, Sep c Y ↔ ∃ y : V, ‖y‖ = 1 ∧ (∀ i, i ≠ 20 → ⟪y, X i⟫ ≤ c) ∧ Congruent Y (fill X y)

end N23
