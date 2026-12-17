import RectCutRank.Spec.Headlines
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace Proof.Square

open Real Spec

/-- An inequality together with what must hold at equality. -/
def Sharp (P : Prop) (x y : ℝ) := x ≤ y ∧ (y ≤ x → P)

namespace Sharp

variable {P Q : Prop} {x y z w : ℝ}

theorem strict (h : x < y) : Sharp P x y := ⟨h.le, fun e => (h.not_ge e).elim⟩

theorem map (h : Sharp P x y) (f : P → Q) : Sharp Q x y := ⟨h.1, f ∘ h.2⟩

theorem left (h : Sharp P x y) (f : z ≤ x) : Sharp P z y :=
  ⟨f.trans h.1, fun e => h.2 (e.trans f)⟩

theorem add (h : Sharp P x y) (k : Sharp Q z w) : Sharp (P ∧ Q) (x+z) (y+w) :=
  ⟨add_le_add h.1 k.1, fun e => ⟨h.2 (by linarith only [e,k.1]),k.2 (by linarith only [e,h.1])⟩⟩

theorem mul (h : Sharp P x y) (p : 0 < z) : Sharp P (z*x) (z*y) :=
  ⟨mul_le_mul_of_nonneg_left h.1 p.le, fun e => h.2 (le_of_mul_le_mul_left e p)⟩

theorem scale (h : Sharp P x y) (p : 0 < z) : Sharp P (x*z) (y*z) :=
  ⟨mul_le_mul_of_nonneg_right h.1 p.le, fun e => h.2 (le_of_mul_le_mul_right e p)⟩

end Sharp

/- At vertices with two nonzero bands the support inequality is strict. -/
theorem edges (L : ℝ) (large : 6 ≤ exp L) :
    ∀ k u v : ℝ, (k=2 ∨ k=3 ∨ k=4) →
      ((u=L ∧ v=0) ∨ (u=k*L/2 ∧ v=0) ∨ (u=k*L/2 ∧ v=k*L/2)) →
      Sharp (u=0 ∨ v=0) (squareEta L * (k*exp L + (4-k)) + 2*(exp u + exp v))
        (4*squareD L*exp ((squareSiteWeight*(k*L)+squareBandWeight*(u+v))/2)) := by
  have t1 : 1/3 < squareBandWeight := by
    unfold squareBandWeight
    linarith only [(Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 4/3)).mpr (by norm_num : (4/3:ℝ)^2 < 2)]
  have t2 : squareBandWeight < 5/12 := by
    unfold squareBandWeight
    linarith only [(Real.sqrt_lt (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (0:ℝ) ≤ 17/12)).mpr
      (by norm_num)]
  have law : 2*squareSiteWeight+squareBandWeight = 1 := by unfold squareSiteWeight; ring
  have lp : 0 < L := Real.exp_lt_exp.mp (by rw [Real.exp_zero]; linarith only [large])
  have zp : 0 < squareZ L := Real.exp_pos _
  have hp : 0 < squareEta L := by unfold squareEta; positivity
  have mp : 0 < squareM L := by unfold squareM; positivity
  have dp : 0 < squareD L := add_pos hp mp
  -- Algebraic lower bounds for the few fractional powers left at contacts.
  let r := exp (L/4)
  have rp : 0 < r := Real.exp_pos _
  have one : 1 ≤ r := Real.one_le_exp_iff.mpr (by positivity)
  have pow (n : ℕ) : r^n = exp ((n:ℝ)*(L/4)) := (Real.exp_nat_mul _ _).symm
  have two : exp (L/2) = r^2 := by rw [pow]; push_cast; congr 1; ring
  have four : exp L = r^4 := by rw [pow]; push_cast; congr 1; ring
  have six : exp (3*L/2) = r^6 := by rw [pow]; push_cast; congr 1; ring
  have eight : exp (2*L) = r^8 := by rw [pow]; push_cast; congr 1; ring
  have cap : 25/16 ≤ r := by
    apply (pow_le_pow_iff_left₀ (by norm_num) rp.le (by decide : (4:ℕ) ≠ 0)).mp
    rw [← four]
    exact le_trans (by norm_num : (25/16:ℝ)^4 ≤ 6) large
  have at₂ (x : ℝ) (h : 1 ≤ x) : ((11*x+3)/(3*x+11))^7 ≤ x^4 := by
    obtain ⟨a,p,rfl⟩ := le_iff_exists_nonneg_add.mp h
    field_simp
    rw [← sub_nonneg]
    ring_nf
    positivity
  have active : 1 ≤ r^2 := one_le_pow₀ one
  have s₂ : r^2*(5/4) ≤ exp ((squareSiteWeight*(2*L)+squareBandWeight*(L+L))/2) := by
    have step : 5/4 ≤ exp (squareBandWeight*L/2) := by
      apply (pow_le_pow_iff_left₀ (by norm_num) (Real.exp_pos _).le (by decide : (6:ℕ) ≠ 0)).mp
      rw [← Real.exp_nat_mul]
      push_cast
      exact le_trans (by norm_num : (5/4:ℝ)^6 ≤ 6)
        (large.trans (Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right t1.le lp.le])))
    refine (mul_le_mul_of_nonneg_left step (by positivity)).trans_eq ?_
    rw [← two,← Real.exp_add]
    congr 1
    linarith only [congrArg (· * L) law]
  have s₃ : r^2*((11*r+3)/(3*r+11)) ≤ exp ((squareSiteWeight*(3*L)+squareBandWeight*(L+0))/2) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (Real.exp_pos _).le (by decide : (7:ℕ) ≠ 0)).mp
    rw [mul_pow]
    conv_rhs => rw [← Real.exp_nat_mul]
    refine (mul_le_mul_of_nonneg_left (at₂ _ one) (by positivity)).trans ?_
    rw [← pow_mul,← pow_add,pow]
    push_cast
    exact Real.exp_le_exp.mpr (by
      linarith only [congrArg (· * L) law,mul_le_mul_of_nonneg_right t2.le lp.le,lp])
  have s₄ : r^2*((11*r^2+3)/(3*r^2+11)) ≤ exp ((squareSiteWeight*(4*L)+squareBandWeight*(L+0))/2) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (Real.exp_pos _).le (by decide : (7:ℕ) ≠ 0)).mp
    rw [mul_pow]
    conv_rhs => rw [← Real.exp_nat_mul]
    refine (mul_le_mul_of_nonneg_left (at₂ _ active) (by positivity)).trans ?_
    rw [← pow_mul,← pow_mul,← pow_add,pow]
    push_cast
    exact Real.exp_le_exp.mpr (by
      linarith only [congrArg (· * L) law,mul_le_mul_of_nonneg_right t2.le lp.le,lp])
  have u₄ : r^4*2 ≤ exp ((squareSiteWeight*(4*L)+squareBandWeight*(2*L+2*L))/2) := by
    have lt : 2/5 ≤ squareBandWeight := by
      unfold squareBandWeight
      linarith only [(Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 7/5)).mpr (by norm_num : (7/5:ℝ)^2 < 2)]
    have step : 2 ≤ exp (squareBandWeight*L) := by
      apply (pow_le_pow_iff_left₀ (by norm_num) (Real.exp_pos _).le (by decide : (5:ℕ) ≠ 0)).mp
      rw [← Real.exp_nat_mul]
      push_cast
      refine le_trans (by norm_num : (2:ℝ)^5 ≤ 6^2) ((pow_le_pow_left₀ (by norm_num) large 2).trans ?_)
      rw [pow_two,← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right lt lp.le])
    refine (mul_le_mul_of_nonneg_left step (by positivity)).trans_eq ?_
    rw [← four,← Real.exp_add]
    congr 1
    linarith only [congrArg (· * L) law]
  have η : squareEta L = r^2+1+1/r^2 := by rw [squareEta,squareZ,two]
  have Δ : squareD L = r^2+1+1/r^2+(r^4+1/r^4)/2 := by rw [squareD,η,squareM,four]
  have branch (k u v w : ℝ) (h : w ≤ exp ((squareSiteWeight*(k*L)+squareBandWeight*(u+v))/2))
      (b : squareEta L*(k*exp L+(4-k))+2*(exp u+exp v) ≤ 4*squareD L*w) :
      squareEta L*(k*exp L+(4-k))+2*(exp u+exp v) ≤ 4*squareD L*exp ((squareSiteWeight*(k*L)+squareBandWeight*(u+v))/2) :=
    b.trans (mul_le_mul_of_nonneg_left h (by positivity))
  have strictBranch (k u v w : ℝ) (h : w ≤ exp ((squareSiteWeight*(k*L)+squareBandWeight*(u+v))/2))
      (b : squareEta L*(k*exp L+(4-k))+2*(exp u+exp v) < 4*squareD L*w) :
      squareEta L*(k*exp L+(4-k))+2*(exp u+exp v) < 4*squareD L*exp ((squareSiteWeight*(k*L)+squareBandWeight*(u+v))/2) :=
    b.trans_le (mul_le_mul_of_nonneg_left h (by positivity))
  have st := congrArg (· * L) law
  have dbl : 2*L/2 = L := by ring
  have twice : 4*L/2 = 2*L := by ring
  have side : squareEta L*(2*exp L+(4-2))+2*(exp L+exp 0) ≤ 4*squareD L*exp ((squareSiteWeight*(2*L)+squareBandWeight*(L+0))/2) := by
    rw [show (squareSiteWeight*(2*L)+squareBandWeight*(L+0))/2 = L/2 by linarith only [st],η,Δ,four,Real.exp_zero,two]
    exact le_of_eq (by field_simp; ring)
  obtain ⟨shift,nonneg,eqr⟩ := le_iff_exists_nonneg_add.mp cap
  intro k u v k0 uv
  rcases k0 with rfl|rfl|rfl <;> rcases uv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨side, fun _ => .inr rfl⟩
  · rw [dbl]; exact ⟨side, fun _ => .inr rfl⟩
  · rw [dbl]
    apply Sharp.strict
    refine strictBranch _ _ _ _ s₂ ?_
    rw [η,Δ,four]
    field_simp
    rw [← sub_pos,← eqr]
    ring_nf
    positivity
  · refine ⟨?_,fun _ => .inr rfl⟩
    refine branch _ _ _ _ s₃ ?_
    rw [η,Δ,four,Real.exp_zero]
    field_simp
    rw [← sub_nonneg,← eqr]
    ring_nf
    positivity
  · refine ⟨?_,fun _ => .inr rfl⟩
    rw [show (squareSiteWeight*(3*L)+squareBandWeight*(3*L/2+0))/2 = 3*(L/4) by linarith only [st],
      show exp (3*(L/4)) = r^3 by rw [pow]; norm_num,η,Δ,four,six,Real.exp_zero]
    field_simp
    rw [← sub_nonneg,← eqr]
    ring_nf
    positivity
  · apply Sharp.strict
    refine strictBranch _ _ _ (r^4) ?_ ?_
    · rw [← four]
      exact Real.exp_le_exp.mpr (by linarith only [st,mul_le_mul_of_nonneg_right t1.le lp.le])
    rw [η,Δ,four,six]
    field_simp
    rw [← sub_pos,← eqr]
    ring_nf
    positivity
  · refine ⟨?_,fun _ => .inr rfl⟩
    refine branch _ _ _ _ s₄ ?_
    rw [η,Δ,four,Real.exp_zero]
    field_simp
    rw [← sub_nonneg,← eqr]
    ring_nf
    positivity
  · refine ⟨?_,fun _ => .inr rfl⟩
    rw [twice,show (squareSiteWeight*(4*L)+squareBandWeight*(2*L+0))/2 = L by linarith only [st],
      η,Δ,four,eight,Real.exp_zero]
    exact le_of_eq (by field_simp; ring)
  · rw [twice]
    apply Sharp.strict
    refine strictBranch _ _ _ _ u₄ ?_
    rw [η,Δ,four,eight]
    field_simp
    rw [← sub_pos,← eqr]
    ring_nf
    positivity

end Proof.Square
