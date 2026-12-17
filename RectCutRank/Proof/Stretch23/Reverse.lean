import RectCutRank.Proof.Stretch23.Bounds

namespace Proof.Cutoff

open Spec Real Aspect

/-- A single log tangent pays for an arbitrary displacement in the
unfavorable orientation. -/
private theorem entropy {w : ℝ} (hw : 0 ≤ w) :
    q*(w/2) - 3*lens (2*w/3) ≤ 65/100 := by
  have u := lens_tangent (log (13/3)) (2*w/3)
  have a : sig (log (13/3)) = 13/16 := by
    rw [sig,Real.exp_log (by norm_num)]
    norm_num
  have b : lens (log (13/3)) = log (8/3)-log (13/3)/2 := by
    rw [lens_formula,softplus,Real.exp_log (by norm_num)]
    have e : 1+(13/3:ℝ) = 8/3*2 := by norm_num
    rw [e,Real.log_mul (by norm_num) (by norm_num)]
    ring
  rw [a,b] at u
  linarith only [u,entropy_logs.1,entropy_logs.2,hw,mul_le_mul_of_nonneg_right qhi.le hw]

private theorem shifted {L w : ℝ} (big : log 23 ≤ L) (hw : 0 ≤ w) :
    q*lens (w+L) ≤ 2*lens L + 3*lens (2*w/3) := by
  have positive : 0 ≤ log 23 := Real.log_nonneg (by norm_num)
  have cost := log23_lens.trans_le (lens_mono positive big)
  have low : 3/4 ≤ S := by linarith only [Sq,qhi]
  rw [add_comm w]
  linarith only [entropy hw,mul_le_mul_of_nonneg_left (lens_step L hw) qpos.le,
    mul_le_mul low cost.le (by norm_num) Spos.le,congrArg (· * lens L) Sq]

/-- Here h is half the remaining site budget. Interpolate at fixed v-h,
using the two endpoints h=0 and h=L, before subtracting the mean penalty. -/
theorem reverse_cost {L h v T J : ℝ} (big : log 23 ≤ L)
    (hl : 0 ≤ h) (hr : h ≤ L) (vp : 0 ≤ v) (mean : 2*(v-h) ≤ 3*T)
    (sites : L*J ≤ 2*(L-h)*lens L) :
    S*J+q*lens v-3*lens T ≤ 2*lens L := by
  let w := max 0 (v-h)
  have hw : 0 ≤ w := le_max_left _ _
  have lw : v ≤ w+h := sub_le_iff_le_add.mp (le_max_right _ _)
  have paid : lens (2*w/3) ≤ lens T := by
    rcases le_total 0 (v-h) with x|x
    · unfold w
      rw [max_eq_right x]
      exact lens_mono (by positivity) (by linarith only [mean])
    unfold w
    rw [max_eq_left x,mul_zero,zero_div,lens_zero]
    exact lens_nonneg T
  have l : 0 < L := by linarith only [log23_three,big]
  have h0 : 0 ≤ L-h := sub_nonneg.mpr hr
  have line : L*lens (w+h) ≤ (L-h)*lens w+h*lens (w+L) := by
    linarith only [chord (show w ≤ w+h by linarith only [hl])
      (show w+h ≤ w+L by linarith only [hr])]
  have left : q*lens w ≤ 2*(1-S)*lens L+3*lens T := by
    linarith only [lens_scale w,paid,mul_nonneg
      (show 0 ≤ 1-S by linarith only [Sp,ppos]) (lens_nonneg L)]
  have right : q*lens (w+L) ≤ 2*lens L+3*lens T := by
    linarith only [shifted big hw,paid]
  apply le_of_mul_le_mul_left _ l
  linarith only [mul_le_mul_of_nonneg_left sites Spos.le,
    mul_le_mul_of_nonneg_left (lens_mono vp lw) (mul_nonneg l.le qpos.le),
    mul_le_mul_of_nonneg_left line qpos.le,mul_le_mul_of_nonneg_left left h0,
    mul_le_mul_of_nonneg_left right hl]

end Proof.Cutoff
