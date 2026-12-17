import RectCutRank.Proof.Stretch23.Wire

namespace Proof.Cutoff

open Spec Real Aspect

/- A common slope for the convex part on [log 2, log 3]. The small
negative correction from the vertical band is kept when bounding the
site correction. -/
theorem peak_slope {L c : ℝ} (big : log 23 ≤ L) (hc : c ≤ log 3) :
    S*sig (c-L) + q*sig (L+c) ≤ 38/29 := by
  let d := exp L
  have hd : 23 ≤ d := (Real.log_le_iff_le_exp (by norm_num)).mp big
  have dp : 0 < d := Real.exp_pos _
  have a : sig (log 3-L) = 3/(d+3) := by
    rw [sig,Real.exp_sub,Real.exp_log (by norm_num)]
    change 3/d/(1+3/d) = _
    field_simp
  have b : sig (L+log 3) = 1-1/(1+3*d) := by
    rw [sig,Real.exp_add,Real.exp_log (by norm_num)]
    change d*3/(1+d*3) = _
    field_simp
    ring
  have small : 1/(3*(d+3)) ≤ 1/(1+3*d) :=
    one_div_le_one_div_of_le (by positivity) (by linarith only)
  have line : S*(3/(d+3)) - q*(1/(3*(d+3))) ≤ 73/1000 := by
    field_simp
    linarith only [Sq,qlo,hd]
  have x := mul_le_mul_of_nonneg_left (sig_mono (sub_le_sub_right hc L)) Spos.le
  have y := mul_le_mul_of_nonneg_left (sig_mono (add_le_add_right hc L)) qpos.le
  rw [a] at x
  rw [b] at y
  linarith only [x,y,line,qhi,mul_le_mul_of_nonneg_left small qpos.le]

/-- The tangent at odds 19/10 bounds the loss of replacing the optimal
real tilt by the integer tilt uniformly in the dimension. -/
theorem peak_cost :
    log (19/10) - 2*log 2/3 ≤ 18/100 ∧
    114/1000 ≤ softplus (log (19/10)) - softplus (2*log 2/3) := by
  constructor
  · rw [← Real.exp_le_exp,Real.exp_sub,Real.exp_log (by norm_num)]
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 5)
    rw [div_le_iff₀ (Real.exp_pos _)]
    norm_num [Finset.sum_range_succ,Nat.factorial]
    linarith only [exp_two.1]
  unfold softplus
  rw [Real.exp_log (by norm_num),← Real.log_div (by norm_num) (by positivity),
    Real.le_log_iff_exp_le (by positivity)]
  refine le_trans (Real.exp_bound' (by norm_num) (by norm_num) (by decide : 0 < 5)) ?_
  rw [le_div_iff₀ (by positivity)]
  norm_num [Finset.sum_range_succ,Nat.factorial]
  linarith only [exp_two.2]

theorem peak {L c : ℝ} (big : log 23 ≤ L) (l : log 2 ≤ c) (r : c ≤ log 3) :
    W L c - W L (log 2) ≤ 12/1000 := by
  have v := tangent (log (19/10)) (2*c/3)
  rw [show sig (log (19/10)) = 19/29 by rw [sig,Real.exp_log (by norm_num)]; norm_num] at v
  rw [wire_delta]
  linarith only [mul_le_mul_of_nonneg_left (upper (log 2-L) (c-L)) Spos.le,
    mul_le_mul_of_nonneg_left (upper (L+log 2) (L+c)) qpos.le,
    mul_le_mul_of_nonneg_right (peak_slope big r) (sub_nonneg.mpr l),
    v,peak_cost.1,peak_cost.2]

end Proof.Cutoff
