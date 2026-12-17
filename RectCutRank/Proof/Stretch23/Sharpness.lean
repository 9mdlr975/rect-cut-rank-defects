import RectCutRank.Proof.Stretch23.Wire

/-! On the other side of the cutoff the size-three wire exceeds the
size-two benchmark uniformly, including in the last dimension 22. -/

namespace Proof.Cutoff

open Spec Real Aspect

private theorem lower_logs :
    4082/100000 < log (25/24) ∧ 39802/100000 < log (67/45) ∧
    softplus (2*log 3/3) - softplus (2*log 2/3) < 17433/100000 := by
  refine ⟨?_,?_,?_⟩
  · rw [Real.lt_log_iff_exp_lt (by norm_num)]
    refine lt_of_le_of_lt (Real.exp_bound' (by norm_num) (by norm_num) (by decide : 0 < 4)) ?_
    norm_num [Finset.sum_range_succ,Nat.factorial]
  · rw [Real.lt_log_iff_exp_lt (by norm_num)]
    refine lt_of_le_of_lt (Real.exp_bound' (by norm_num) (by norm_num) (by decide : 0 < 5)) ?_
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have x : 15874/10000 ≤ exp (2*log 2/3) := by
    apply (pow_le_pow_iff_left₀ (by norm_num) (Real.exp_pos _).le (by decide : (3:ℕ) ≠ 0)).mp
    rw [cube_exp,Real.exp_log (by norm_num)]
    norm_num
  have y : exp (2*log 3/3) ≤ 20801/10000 := by
    apply (pow_le_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by decide : (3:ℕ) ≠ 0)).mp
    rw [cube_exp,Real.exp_log (by norm_num)]
    norm_num
  unfold softplus
  rw [← Real.log_div (by positivity) (by positivity),Real.log_lt_iff_lt_exp (by positivity)]
  refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 5)
  rw [div_lt_iff₀ (by positivity)]
  norm_num [Finset.sum_range_succ,Nat.factorial]
  linarith only [x,y]

private theorem lower_ratios {d : ℝ} (lo : 3 ≤ d) (hi : d ≤ 22) :
    S*log (25/24)+q*log (67/45) ≤
      S*log ((d+3)/(d+2))+q*log ((1+3*d)/(1+2*d)) := by
  have dp : 0 < d := by linarith only [lo]
  have bound (x a : ℝ) (hx : 0 < x) (ha : 0 < a) :
      log a - log x ≤ a/x-1 := by
    rw [← Real.log_div ha.ne' hx.ne']
    exact Real.log_le_sub_one_of_pos (by positivity)
  have first := bound ((d+3)/(d+2)) (25/24) (by positivity) (by norm_num)
  have second := bound ((1+3*d)/(1+2*d)) (67/45) (by positivity) (by norm_num)
  have pay : q*((67/45)/((1+3*d)/(1+2*d))-1) ≤ -S*((25/24)/((d+3)/(d+2))-1) := by
    have coeff : q*24*(d+3) ≤ S*45*(1+3*d) := by
      have a : q ≤ 5/4 := by linarith only [qhi]
      have b : 3/4 ≤ S := by linarith only [Sq,qhi]
      linarith only [lo,a,b,mul_le_mul_of_nonneg_right a dp.le,
        mul_le_mul_of_nonneg_right b dp.le]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right coeff (sub_nonneg.mpr hi)]
  linarith only [pay,mul_le_mul_of_nonneg_left first Spos.le,
    mul_le_mul_of_nonneg_left second qpos.le]

theorem three_wins {d : ℝ} (lo : 3 ≤ d) (hi : d ≤ 22) :
    W (log d) (log 2)+1/10000 < W (log d) (log 3) := by
  have dp : 0 < d := by linarith only [lo]
  rw [add_comm,← lt_sub_iff_add_lt,three_delta,Real.exp_log dp]
  obtain ⟨a,b,c⟩ := lower_logs
  linarith only [lower_ratios lo hi,mul_lt_mul_of_pos_left a Spos,
    mul_lt_mul_of_pos_left b qpos,c,Sq,qlo,qhi]

end Proof.Cutoff
