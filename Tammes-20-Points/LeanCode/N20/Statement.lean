import Tammes.Model

/-! # The theorem for 20 points

The rational point table is `upstream/20/data/best.txt`, rounded to 12 decimals (Table 1 of the paper).

Two points, number 5 and number 12, are not fixed: they can be moved a little without coming too close to another point. The other 18 points
form the rigid core. -/

namespace N20
open Tammes
open scoped RealInnerProductSpace

/-- Rounded coordinates, unit `10⁻¹²`. -/
def table : Fin 20 → Fin 3 → ℤ := ![
  ![-237198406126, 340427275197, 909860531309], ![536714042585, -723738838762, -433751230269], ![765180124221, -558841963569, 319679585290],
  ![854584155436, 226846190816, 467147436031], ![-316407743643, 367444107691, -874569018137], ![49648620797, -931117615260, 361323955760],
  ![-249496731609, -887414958115, -387615883355], ![958809859944, -56869283295, -278297569326], ![-482227886594, 818827388782, 311412865456],
  ![20386045262, -360749992874, -932439730921], ![482715370130, 288960291200, -826733222720], ![348375880232, -211058677207, 913284446845],
  ![-49648620804, 931117615236, -361323955820], ![-858090586590, 428447950988, -283042220350], ![698269112187, 696017102237, -167273549492],
  ![-804091914135, -584251178974, 109939772101], ![-874970200698, 133903802058, 465292294890], ![294377207777, 801640452755, 520302454393],
  ![-721611453817, -283557991902, -631562961983], ![-415316874561, -436031677025, 798366000238]]

/-- `X` with the points `y₁`, `y₂` in place of the points number 5 and 12: the core of `X` and two other points -/
def fill (X : Fin 20 → V) (y₁ y₂ : V) : Fin 20 → V := fun i => if i = 5 then y₁ else if i = 12 then y₂ else X i

/-- There is a configuration `X` of 20 unit vectors with largest inner product `c`; `c` lies in an interval of length `1.81·10⁻¹³`, the coordinates of
`X` are known up to `10⁻¹¹`, exactly 39 pairs have the inner product `c`, and none of these pairs contains one of the points number 5 and 12. The
configurations of 20 unit vectors whose inner products are at most `c` are, up to isometries and the numbering, exactly the following: the 18 points
of `X` other than number 5 and 12 (the core), together with two unit vectors `y₁`, `y₂` whose inner products with the points of the core and with each
other are at most `c`. All of them contain the 39 pairs with inner product `c`; in particular no 20 points have a larger least angle. -/
def Tammes20 : Prop := ∃ (c : ℝ) (X : Fin 20 → V),
  (676477138129561 / 10 ^ 15 : ℝ) ≤ c ∧ c ≤ (676477138129742 / 10 ^ 15 : ℝ) ∧
  Sep c X ∧ (∀ i m, |X i m - (table i m : ℝ) / 10 ^ 12| < 1 / 10 ^ 11) ∧
  {p : Fin 20 × Fin 20 | p.1 < p.2 ∧ ⟪X p.1, X p.2⟫ = c}.ncard = 39 ∧
  (∀ i, i ≠ 5 → ⟪X 5, X i⟫ < c) ∧ (∀ i, i ≠ 12 → ⟪X 12, X i⟫ < c) ∧
  ∀ Y : Fin 20 → V, Sep c Y ↔ ∃ y₁ y₂ : V, ‖y₁‖ = 1 ∧ ‖y₂‖ = 1 ∧ ⟪y₁, y₂⟫ ≤ c ∧
    (∀ i, i ≠ 5 → i ≠ 12 → ⟪y₁, X i⟫ ≤ c ∧ ⟪y₂, X i⟫ ≤ c) ∧ Congruent Y (fill X y₁ y₂)

end N20
