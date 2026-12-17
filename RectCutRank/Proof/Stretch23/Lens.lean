import RectCutRank.Proof.Chart

/-!
The centered softplus is the even lens. Its supporting lines give the
chords needed for the four sites and the quantitative loss on the mean.
-/

namespace Proof.Cutoff

open Spec Real Aspect Set

noncomputable def S : ℝ := 2*s

theorem qlo : 123606/100000 < q := by
  unfold q
  linarith only [(Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 223606/100000)).mpr
    (by norm_num : (223606/100000:ℝ)^2 < 5)]

theorem qhi : q < 123607/100000 := by
  unfold q
  linarith only [(Real.sqrt_lt (by norm_num : (0:ℝ) ≤ 5)
    (by norm_num : (0:ℝ) ≤ 223607/100000)).mpr (by norm_num)]

theorem Sq : S+q = 2 := by unfold S s q; ring
theorem Sp : S+p = 1 := by unfold S s p; ring
theorem sumWeights : 4*s+p+q = 3 := by unfold s p q; ring
theorem Spos : 0 < S := by linarith only [Sq,qhi]
theorem spos : 0 < s := by have h := Spos; unfold S at h; linarith only [h]
theorem ppos : 0 < p := by linarith only [Sq,Sp,qlo]
theorem qpos : 0 < q := by linarith only [qlo]

theorem sig_pos (x : ℝ) : 0 < sig x := by unfold sig; positivity

theorem sig_le (x : ℝ) : sig x ≤ 1 := by
  unfold sig
  rw [div_le_iff₀ (by positivity)]
  linarith only

theorem sig_mono {x y : ℝ} (h : x ≤ y) : sig x ≤ sig y := by
  unfold sig
  field_simp
  linarith only [Real.exp_le_exp.mpr h]

theorem sig_ge {x k : ℝ} (h : k*(1+exp x) ≤ exp x) : k ≤ sig x :=
  (le_div_iff₀ (by positivity)).mpr h

theorem sig_bound {x k : ℝ} (h : exp x ≤ k*(1+exp x)) : sig x ≤ k :=
  (div_le_iff₀ (by positivity)).mpr h

theorem sig_zero : sig 0 = 1/2 := by norm_num [sig]

theorem soft_deriv (v : ℝ) : HasDerivAt softplus (sig v) v :=
  ((Real.hasDerivAt_exp v).const_add 1).log (by positivity)

theorem tangent (x y : ℝ) : sig x*(y-x) ≤ softplus y-softplus x := by
  have step (a b : ℝ) (lt : a < b) :
      sig a*(b-a) ≤ softplus b-softplus a ∧ softplus b-softplus a ≤ sig b*(b-a) := by
    have c : Continuous softplus := continuous_iff_continuousAt.mpr fun z => (soft_deriv z).continuousAt
    obtain ⟨z,hz,eq⟩ := exists_hasDerivAt_eq_slope softplus sig lt c.continuousOn (fun v _ => soft_deriv v)
    rw [eq_div_iff (sub_ne_zero.mpr lt.ne')] at eq
    rw [← eq]
    exact ⟨mul_le_mul_of_nonneg_right (sig_mono hz.1.le) (sub_nonneg.mpr lt.le),
      mul_le_mul_of_nonneg_right (sig_mono hz.2.le) (sub_nonneg.mpr lt.le)⟩
  rcases lt_trichotomy x y with h|h|h
  · exact (step _ _ h).1
  · rw [h,sub_self,sub_self,mul_zero]
  linarith only [(step _ _ h).2]

theorem upper (x y : ℝ) : softplus y-softplus x ≤ sig y*(y-x) := by
  linarith only [tangent y x]

theorem lens_formula (z : ℝ) : lens z = softplus z - z/2 - log 2 := by
  have e : 1 + exp z = 2 * exp (z/2) * cosh (z/2) := by
    have h : exp z = exp (z/2) * exp (z/2) := by rw [← Real.exp_add, add_halves]
    rw [h, Real.cosh_eq, Real.exp_neg]
    field_simp
    ring
  rw [softplus,e,Real.log_mul (by positivity) (Real.cosh_pos _).ne',
      Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp,lens]
  ring

theorem lens_zero : lens 0 = 0 := by simp [lens]
theorem lens_neg (x : ℝ) : lens (-x) = lens x := by rw [lens,neg_div,Real.cosh_neg,lens]

theorem lens_abs (x : ℝ) : lens |x| = lens x := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h,lens_neg]

theorem lens_tangent (x y : ℝ) : (sig x-1/2)*(y-x) ≤ lens y-lens x := by
  rw [lens_formula,lens_formula]
  linarith only [tangent x y]

theorem lens_nonneg (x : ℝ) : 0 ≤ lens x := by
  have h := lens_tangent 0 x
  rw [sig_zero,lens_zero] at h
  linarith only [h]

theorem lens_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : lens x ≤ lens y := by
  have p := sig_mono hx
  rw [sig_zero] at p
  exact sub_nonneg.mp ((mul_nonneg (sub_nonneg.mpr p)
    (sub_nonneg.mpr h)).trans (lens_tangent x y))

theorem lens_step (x : ℝ) {y : ℝ} (hy : 0 ≤ y) : lens (x+y) ≤ lens x+y/2 := by
  linarith only [lens_tangent (x+y) x,mul_le_mul_of_nonneg_right (sig_le (x+y)) hy]

theorem chord {x y z : ℝ} (l : x ≤ y) (r : y ≤ z) :
    (z-x)*lens y ≤ (z-y)*lens x + (y-x)*lens z := by
  linarith only [mul_le_mul_of_nonneg_left (lens_tangent y x) (sub_nonneg.mpr r),
    mul_le_mul_of_nonneg_left (lens_tangent y z) (sub_nonneg.mpr l)]

theorem slope {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : y*lens x ≤ x*lens y := by
  have a := chord hx h
  rw [lens_zero] at a
  linarith only [a]

theorem combine_sites {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x+y ≤ z) :
    lens x + lens y ≤ lens z := by
  have a := slope hx (le_add_of_nonneg_right hy)
  have b := slope hy (le_add_of_nonneg_left hx)
  rcases (add_nonneg hx hy).eq_or_lt with eq|lt
  · rw [show x=0 by linarith,show y=0 by linarith,lens_zero,add_zero]
    exact lens_nonneg _
  refine le_trans ?_ (lens_mono lt.le h)
  apply le_of_mul_le_mul_left _ lt
  linarith only [a,b]

/-- A fixed-scale quadratic lower bound. The double and triple angle
identities reduce it to a polynomial nonnegative on [1,∞). -/
theorem lens_scale (w : ℝ) : q*lens w ≤ 3*lens (2*w/3) := by
  let x := cosh (w/6)
  have eq : cosh (w/2) = 4*x^3-3*x := by
    rw [show w/2 = 3*(w/6) by ring,Real.cosh_three_mul]
  have eq' : cosh (2*w/3/2) = 2*x^2-1 := by
    rw [show 2*w/3/2 = 2*(w/6) by ring,Real.cosh_two_mul]
    unfold x
    linarith only [Real.cosh_sq_sub_sinh_sq (w/6)]
  have hx : 1 ≤ x := by
    have pos : 0 < x := Real.cosh_pos _
    unfold x at *
    nlinarith only [pos,Real.cosh_sq_sub_sinh_sq (w/6),sq_nonneg (sinh (w/6))]
  have h : cosh (w/2)^4 ≤ cosh (2*w/3/2)^9 := by
    rw [eq,eq']
    obtain ⟨z,hz,e⟩ := le_iff_exists_nonneg_add.mp hx
    rw [← e,← sub_nonneg]
    ring_nf
    positivity
  have a := Real.log_le_log (by positivity) h
  rw [Real.log_pow,Real.log_pow] at a
  push_cast at a
  change 4*lens w ≤ 9*lens (2*w/3) at a
  linarith only [a,mul_le_mul_of_nonneg_right
    (show q ≤ 4/3 by linarith only [qhi]) (lens_nonneg w)]

end Proof.Cutoff
