import RectCutRank.Proof.Stretch23.Lens

/-! Rational certificates for the slopes and the short-wire comparison. -/

namespace Proof.Cutoff

open Spec Real Aspect

theorem log_two : 2/3 < log 2 ∧ log 2 < 1 := by
  constructor
  · rw [Real.lt_log_iff_exp_lt (by norm_num)]
    refine lt_of_le_of_lt (Real.exp_bound' (by norm_num) (by norm_num) (by decide : 0 < 5)) ?_
    norm_num [Finset.sum_range_succ,Nat.factorial]
  linarith only [Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ) < 2) (by norm_num)]

theorem log23_three : 3 < log 23 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have a : exp 1 ≤ 11/4 := by
    refine le_trans (Real.exp_bound' (by norm_num) (by norm_num) (by decide : 0 < 5)) ?_
    norm_num [Finset.sum_range_succ,Nat.factorial]
  rw [show (3:ℝ) = 1+1+1 by norm_num,Real.exp_add,Real.exp_add,← sq,← pow_succ]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le a 3).trans_lt (by norm_num)

theorem log3_two : log 3 < 2 := by
  have h := Real.log_lt_log (by norm_num : (0:ℝ)<3) (by norm_num : (3:ℝ) < 2*2)
  rw [Real.log_mul (by norm_num) (by norm_num)] at h
  linarith only [h,log_two.2]

theorem log23_lens : 9/10 < lens (log 23) := by
  have b : exp (9/10) < 5/2 := by
    refine lt_of_le_of_lt (Real.exp_bound' (by norm_num) (by norm_num) (by decide : 0 < 5)) ?_
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have h : 9/10+9/10 < log 24 + log 24 - log 23 - (log 2 + log 2) := by
    rw [← Real.exp_lt_exp,Real.exp_sub,Real.exp_sub,Real.exp_add,Real.exp_add,Real.exp_add,
      Real.exp_log (by norm_num : (0:ℝ) < 24),Real.exp_log (by norm_num : (0:ℝ) < 23),
      Real.exp_log (by norm_num : (0:ℝ) < 2)]
    exact lt_trans (mul_self_lt_mul_self (Real.exp_pos _).le b) (by norm_num)
  rw [lens_formula,softplus,Real.exp_log (by norm_num),show (1:ℝ)+23=24 by norm_num]
  linarith only [h]

theorem entropy_logs : log (13/3) < 147/100 ∧ 98/100 < log (8/3) := by
  constructor
  · rw [Real.log_lt_iff_lt_exp (by norm_num)]
    refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 7)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  refine lt_of_le_of_lt (Real.exp_bound' (by norm_num) (by norm_num) (by decide : 0 < 6)) ?_
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem cube_exp (x : ℝ) : (exp (2*x/3))^3 = (exp x)^2 := by
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul]
  push_cast
  congr 1
  ring

theorem exp_two : 15873/10000 ≤ exp (2*log 2/3) ∧ exp (2*log 2/3) ≤ 15875/10000 := by
  have a := cube_exp (log 2)
  rw [Real.exp_log (by norm_num)] at a
  constructor
  · apply (pow_le_pow_iff_left₀ (by norm_num) (Real.exp_pos _).le (by decide : (3:ℕ) ≠ 0)).mp
    rw [a]
    norm_num
  apply (pow_le_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by decide : (3:ℕ) ≠ 0)).mp
  rw [a]
  norm_num

theorem sig_two : 6134/10000 ≤ sig (2*log 2/3) ∧ sig (2*log 2/3) ≤ 6136/10000 := by
  exact ⟨sig_ge (by linarith only [exp_two.1]),sig_bound (by linarith only [exp_two.2])⟩

theorem exp_three : 208/100 ≤ exp (2*log 3/3) ∧ exp (2*log 3/3) ≤ 21/10 := by
  have a := cube_exp (log 3)
  rw [Real.exp_log (by norm_num)] at a
  constructor
  · apply (pow_le_pow_iff_left₀ (by norm_num) (Real.exp_pos _).le (by decide : (3:ℕ) ≠ 0)).mp
    rw [a]
    norm_num
  apply (pow_le_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by decide : (3:ℕ) ≠ 0)).mp
  rw [a]
  norm_num

theorem crossover_logs :
    log (26/25) < 3923/100000 ∧ log (70/47) < 3984/10000 ∧
    1742/10000 < softplus (2*log 3/3) - softplus (2*log 2/3) := by
  refine ⟨?_,?_,?_⟩
  · rw [Real.log_lt_iff_lt_exp (by norm_num)]
    refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 4)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  · rw [Real.log_lt_iff_lt_exp (by norm_num)]
    refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 6)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  unfold softplus
  rw [← Real.log_div (by positivity) (by positivity),Real.lt_log_iff_exp_lt (by positivity)]
  have z : exp (1742/10000) < 119033/100000 := by
    refine lt_of_le_of_lt (Real.exp_bound' (by norm_num) (by norm_num) (by decide : 0 < 5)) ?_
    norm_num [Finset.sum_range_succ,Nat.factorial]
  refine z.trans_le ((le_div_iff₀ (by positivity)).mpr ?_)
  linarith only [exp_three.1,exp_two.2]

end Proof.Cutoff
