import Tammes.Model

/-! # The theorem for 18 points

The rational point table is `upstream/18/data/best.txt`, rounded to 12 decimals (Table 1 of the paper). -/

namespace N18
open Tammes
open scoped RealInnerProductSpace

/-- Rounded coordinates, unit `10⁻¹²`. -/
def table : Fin 18 → Fin 3 → ℤ := ![
  ![-588102305073, 167575111703, 791235907113], ![651444848015, 341099581126, -677695127436], ![163866757319, -937841646122, 305942368176],
  ![766579367751, -391768279416, 508796313058], ![179806189189, -831658928453, -525369547132], ![41518370434, -368409858384, 928735915728],
  ![-630009672893, -684529746179, -366751739816], ![-709571872000, 80458841308, -700024380520], ![-603748592073, -643837112446, 470065325467],
  ![939541648789, 324528580749, 109282617411], ![386387108898, 916155667345, -106601103506], ![862451287186, -388917210631, -323915390969],
  ![44200312936, -146139465754, -988276069166], ![-669247858731, 735734604493, -103932166991], ![480129401219, 336004949396, 810294040498],
  ![-996549144540, -13219142640, 81945450051], ![-140511840811, 830110304341, 539604767602], ![-116741164565, 672232234281, -731078192596]]

/-- There is a configuration `X` of 18 unit vectors with largest inner product `c`; `c` lies in an interval of length `2.01·10⁻¹³`, the
coordinates of `X` are known up to `10⁻¹¹`, exactly 34 pairs have the inner product `c`, and every configuration of 18 unit vectors whose
inner products are at most `c` is congruent to `X`. In particular no 18 points have a larger least angle. -/
def Tammes18 : Prop := ∃ (c : ℝ) (X : Fin 18 → V),
  (648695832223016 / 10 ^ 15 : ℝ) ≤ c ∧ c ≤ (648695832223217 / 10 ^ 15 : ℝ) ∧
  Sep c X ∧ (∀ i m, |X i m - (table i m : ℝ) / 10 ^ 12| < 1 / 10 ^ 11) ∧
  {p : Fin 18 × Fin 18 | p.1 < p.2 ∧ ⟪X p.1, X p.2⟫ = c}.ncard = 34 ∧
  ∀ Y : Fin 18 → V, Sep c Y → Congruent Y X

end N18
