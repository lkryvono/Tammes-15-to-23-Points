import Tammes.Model

/-! # The theorem for 15 points

The rational point table is `upstream/15/data/superset.txt`, rounded to 12 decimals (Table 1 of the paper). There are two optimal configurations. They
differ only in the point number 3, which has two possible places: `x 3` and `x 15`. The points `x 16` and `x 17` of the paper are the other places of
the points number 8 and 12; the theorem of the paper gives only their coordinates. -/

namespace N15
open Tammes
open scoped RealInnerProductSpace

/-- Rounded coordinates, unit `10⁻¹²`. -/
def table : Fin 18 → Fin 3 → ℤ := ![
  ![482650813282, 873354589561, 65574029388], ![-391267143188, 872880987155, 291528394714], ![87603500396, -974384317419, 207125152232],
  ![-149193199444, 804188620237, -575345159293], ![217200610730, 495353857610, 841099548478], ![-968644091695, 192085824199, 157580645280],
  ![912094152906, 145707106343, 383214946727], ![357766444803, -396279236927, 845556584360], ![-484205658369, -71976116223, 871988715005],
  ![-741534461658, -670618935608, 19921982271], ![93777519495, 42668410345, -994678432256], ![-132416403252, -756284404062, -640702580236],
  ![806936060998, -569175089241, -157778044257], ![-737994712008, -87512213844, -669107926627], ![820763770188, 263028332646, -507112344330],
  ![-347007803764, 722911800565, -597481474802], ![-534714253733, -268610472936, 801204768261], ![708184854312, -617338742401, -342588804915]]

/-- the first configuration: the points `x 0, ..., x 14` -/
def first (x : Fin 18 → V) : Fin 15 → V := fun i => x (Fin.castLE (by decide) i)

/-- the second configuration: the same points, but `x 15` in place of `x 3` -/
def second (x : Fin 18 → V) : Fin 15 → V := fun i => if i = 3 then x 15 else x (Fin.castLE (by decide) i)

/-- There are unit vectors `x 0, ..., x 17` and a number `c` such that `x 0, ..., x 14` and the same points with `x 15` in place of `x 3` are two
configurations of 15 unit vectors with largest inner product `c`; `c` lies in an interval of length `6·10⁻¹⁴`, the coordinates are known up to
`10⁻¹¹`, and in each of the two configurations exactly 30 pairs have the inner product `c`. The two configurations are not congruent, and every
configuration of 15 unit vectors whose inner products are at most `c` is congruent to one of them. In particular no 15 points have a larger least
angle. -/
def Tammes15 : Prop := ∃ (c : ℝ) (x : Fin 18 → V),
  (592605902925044 / 10 ^ 15 : ℝ) ≤ c ∧ c ≤ (592605902925104 / 10 ^ 15 : ℝ) ∧
  OnSphere x ∧ (∀ i m, |x i m - (table i m : ℝ) / 10 ^ 12| < 1 / 10 ^ 11) ∧
  Sep c (first x) ∧ {p : Fin 15 × Fin 15 | p.1 < p.2 ∧ ⟪first x p.1, first x p.2⟫ = c}.ncard = 30 ∧
  Sep c (second x) ∧ {p : Fin 15 × Fin 15 | p.1 < p.2 ∧ ⟪second x p.1, second x p.2⟫ = c}.ncard = 30 ∧
  ¬ Congruent (first x) (second x) ∧
  ∀ Y : Fin 15 → V, Sep c Y → Congruent Y (first x) ∨ Congruent Y (second x)

end N15
