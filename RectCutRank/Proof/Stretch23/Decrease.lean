import RectCutRank.Proof.Stretch23.Wire

namespace Proof.Cutoff

open Spec Real Aspect

private theorem fall {L a b : ℝ} (h : a ≤ b) (k : S*sig (b-L)+q ≤ 2*sig (2*a/3)) :
    W L b ≤ W L a := by
  apply sub_nonpos.mp
  rw [wire_delta]
  have v := upper (L+a) (L+b)
  have e : softplus (L+b)-softplus (L+a) ≤ b-a := by
    linarith only [v,mul_le_mul_of_nonneg_right (sig_le (L+b)) (sub_nonneg.mpr h)]
  linarith only [mul_le_mul_of_nonneg_left (upper (a-L) (b-L)) Spos.le,
    mul_le_mul_of_nonneg_left e qpos.le,tangent (2*a/3) (2*b/3),
    mul_le_mul_of_nonneg_right k (sub_nonneg.mpr h)]

private theorem at_lower {x z : ℝ} (xp : 0 < x) (zp : 0 ≤ z) (pow : z^3 ≤ x^2) :
    z/(1+z) ≤ sig (2*log x/3) := by
  have k : z ≤ exp (2*log x/3) := by
    apply (pow_le_pow_iff_left₀ zp (Real.exp_pos _).le (by decide : (3:ℕ) ≠ 0)).mp
    rw [cube_exp,Real.exp_log xp]
    exact pow
  unfold sig
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [k]

private theorem at_upper {L b x : ℝ} (big : log 23 ≤ L) (xp : 0 < x) (r : b ≤ log x) :
    sig (b-L) ≤ x/(23+x) := by
  refine le_trans (sig_mono (sub_le_sub r big)) ?_
  rw [sig,Real.exp_sub,Real.exp_log xp,Real.exp_log (by norm_num)]
  field_simp
  linarith only

/-- Four bands suffice. On each, the slope of the positive terms at the
right endpoint is bounded by the slope of the penalty at the left endpoint. -/
theorem right_wire {L c : ℝ} (big : log 23 ≤ L) (lo : log 3 ≤ c) (hi : c ≤ L) :
    W L c < W L (log 2) := by
  have h34 : log 3 ≤ log 4 := Real.log_le_log (by norm_num) (by norm_num)
  have h47 : log 4 ≤ log 7 := Real.log_le_log (by norm_num) (by norm_num)
  have h7 : log 7 ≤ log 10 := Real.log_le_log (by norm_num) (by norm_num)
  have a (b : ℝ) (l : log 3 ≤ b) (r : b ≤ log 4) : W L b ≤ W L (log 3) := by
    apply fall l
    linarith only [at_lower (x := 3) (z := 52/25) (by norm_num) (by norm_num) (by norm_num),
      mul_le_mul_of_nonneg_left (at_upper big (by norm_num) r) Spos.le,Sq,qhi]
  have b (y : ℝ) (l : log 4 ≤ y) (r : y ≤ log 7) : W L y ≤ W L (log 4) := by
    apply fall l
    linarith only [at_lower (x := 4) (z := 5/2) (by norm_num) (by norm_num) (by norm_num),
      mul_le_mul_of_nonneg_left (at_upper big (by norm_num) r) Spos.le,Sq,qhi]
  have e (y : ℝ) (l : log 7 ≤ y) (r : y ≤ log 10) : W L y ≤ W L (log 7) := by
    apply fall l
    linarith only [at_lower (x := 7) (z := 3) (by norm_num) (by norm_num) (by norm_num),
      mul_le_mul_of_nonneg_left (at_upper big (by norm_num) r) Spos.le,Sq,qhi]
  refine lt_of_le_of_lt ?_ (three_loses big)
  rcases le_total c (log 4) with h|h
  · exact a c lo h
  refine le_trans ?_ (a _ h34 le_rfl)
  rcases le_total c (log 7) with k|k
  · exact b c h k
  refine le_trans ?_ (b _ h47 le_rfl)
  rcases le_total c (log 10) with m|m
  · exact e c k m
  refine le_trans (fall m ?_) (e _ h7 le_rfl)
  have x := sig_mono (sub_nonpos.mpr hi)
  rw [sig_zero] at x
  linarith only [at_lower (x := 10) (z := 9/2) (by norm_num) (by norm_num) (by norm_num),
    mul_le_mul_of_nonneg_left x Spos.le,Sq,qhi]

end Proof.Cutoff
