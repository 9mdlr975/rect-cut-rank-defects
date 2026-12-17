import RectCutRank.Spec.Headlines
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace Proof.Aspect

open Spec Real Set Filter Topology

noncomputable def total (x : CutProfile) : ℝ := x 0 + x 1 + x 2 + x 3

noncomputable def s := (3-√(5:ℝ))/2
noncomputable def p := √(5:ℝ)-2
noncomputable def q := √(5:ℝ)-1
noncomputable def α := q/2
noncomputable def sig (x : ℝ) := exp x/(1+exp x)
noncomputable def C (x : CutProfile) := s*total x + p*x 4 + q*x 5
noncomputable def tilt (x y : CutProfile) := C (x-y)/3
noncomputable def value (x y : CutProfile) := C (fun i => softplus (x i-y i)) - 3*softplus (tilt x y)
noncomputable def plus (x y : CutProfile) := C (fun i => max 0 (x i-y i))
noncomputable def deficit (L : ℝ) (x y : CutProfile) := x 4+y 5+(4*L-total y)

def Coarse (L : ℝ) (x y : CutProfile) :=
  x 4-y 4 ≤ -100 ∧ 100 ≤ x 5-y 5 ∧
  min (x 0-y 0) (x 3-y 3) ≤ -100 ∧ min (x 1-y 1) (x 2-y 2) ≤ -100 ∧
  deficit L x y/25 ≤ q*L-(plus x y-α*C (x-y))
noncomputable def reserve := 2*log 2 - 3*softplus (2*log 2/3)
noncomputable def ideal := 3*(α*log α+s*log s)+2*s*log 2

def Fine (L : ℝ) (x y : CutProfile) :=
  deficit L x y ≤ 1/100 ∧
  -1/100 ≤ max (x 0-y 0) (x 3-y 3) ∧ -1/100 ≤ max (x 1-y 1) (x 2-y 2) ∧
  7/5 < exp (tilt x y) ∧ exp (tilt x y) < 2

def Rigid (x : CutProfile) :=
  (∀ i, ∃ n : ℕ, exp (x i) = n) ∧
  (x 4 = 0 → x 0 = x 1 ∧ x 2 = x 3 ∧ x 5 = x 0+x 2) ∧
  (x 5 = 0 → x 0 = x 3 ∧ x 1 = x 2 ∧ x 4 = x 0+x 1)

noncomputable def chart (a c b e : ℝ) :=
  s*(softplus (a-b)+softplus (a-e)+softplus (c-e)+softplus (c-b))+
    p*softplus (-(b+e))+q*softplus (a+c)-3*softplus ((2*(a+c)-(b+e))/3)

noncomputable def optimum (L : ℝ) := chart L (log 2) L L

noncomputable def row (a c : ℝ) : CutProfile := ![a,a,c,c,0,a+c]
noncomputable def other (b e : ℝ) : CutProfile := ![b,e,e,b,b+e,0]

def Winner (L : ℝ) (x y : CutProfile) :=
  (x = row L (log 2) ∨ x = row (log 2) L) ∧ y = other L L

abbrev Shape := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

abbrev Bounds (a b r : ℕ) : Prop := a ≤ b*r ∧ b ≤ a*r ∧ r ≤ a*b

abbrev Fits (n : ℕ) (p : Shape) : Prop :=
  let (a,b,c,d,u,v) := p
  0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ a ≤ n ∧ b ≤ n ∧ c ≤ n ∧ d ≤ n ∧
  Bounds a b u ∧ Bounds c d u ∧ Bounds b c v ∧ Bounds d a v ∧
  (u = 1 → v = a*c) ∧ (v = 1 → u = b*d)

noncomputable def logs (v : Shape) : CutProfile :=
  ![log v.1,log v.2.1,log v.2.2.1,log v.2.2.2.1,log v.2.2.2.2.1,log v.2.2.2.2.2]



end Proof.Aspect
