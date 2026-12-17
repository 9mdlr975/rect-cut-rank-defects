import RectCutRank.Proof.Stretch23.Wire

namespace Proof.Cutoff

open Spec Real Aspect

theorem rise {L a b : ℝ} (ab : a ≤ b)
    (h : 1/200 ≤ S*sig (a-L)+q*sig (L+a)-2*sig (2*b/3)) :
    (b-a)/200 ≤ W L b-W L a := by
  rw [wire_delta]
  linarith only [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr ab),
    mul_le_mul_of_nonneg_left (tangent (a-L) (b-L)) Spos.le,
    mul_le_mul_of_nonneg_left (tangent (L+a) (L+b)) qpos.le,upper (2*a/3) (2*b/3)]

theorem small_rise {L a : ℝ} (big : log 23 ≤ L) (l : 0 ≤ a) (r : a ≤ log (3/2)) :
    (log (3/2)-a)/200 ≤ W L (log (3/2))-W L a := by
  apply rise r
  have v : 23/24 ≤ sig (L+a) := by
    refine le_trans ?_ (sig_mono (show log 23 ≤ L+a by linarith only [big,l]))
    rw [sig,Real.exp_log (by norm_num)]
    norm_num
  have c : exp (2*log (3/2)/3) ≤ 4/3 := by
    apply (pow_le_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by decide : (3:ℕ) ≠ 0)).mp
    rw [cube_exp,Real.exp_log (by norm_num)]
    norm_num
  have t : sig (2*log (3/2)/3) ≤ 4/7 := sig_bound (by linarith only [c])
  linarith only [mul_pos Spos (sig_pos (a-L)),mul_le_mul_of_nonneg_left v qpos.le,t,qlo]

theorem gain_slope {L a : ℝ} (big : log 23 ≤ L) (l : log (3/2) ≤ a) :
    q ≤ S*sig (a-L) + q*sig (L+a) := by
  let d := exp L
  have hd : 23 ≤ d := (Real.log_le_iff_le_exp (by norm_num)).mp big
  have dp : 0 < d := Real.exp_pos _
  have x : sig (log (3/2)-L) = 3/(2*d+3) := by
    rw [sig,Real.exp_sub,Real.exp_log (by norm_num)]
    change 3/2/d/(1+3/2/d) = _
    field_simp
  have y : sig (L+log (3/2)) = 1-2/(2+3*d) := by
    rw [sig,Real.exp_add,Real.exp_log (by norm_num)]
    change d*(3/2)/(1+d*(3/2)) = _
    field_simp
    ring
  have gain : q*(2/(2+3*d)) ≤ S*(3/(2*d+3)) := by
    field_simp
    have u : q ≤ 5/4 := by linarith only [qhi]
    have v : 3/4 ≤ S := by linarith only [Sq,qhi]
    linarith only [hd,u,v,mul_le_mul_of_nonneg_right u dp.le,mul_le_mul_of_nonneg_right v dp.le]
  have h := mul_le_mul_of_nonneg_left (sig_mono (sub_le_sub_right l L)) Spos.le
  have k := mul_le_mul_of_nonneg_left (sig_mono (add_le_add_right l L)) qpos.le
  rw [x] at h
  rw [y] at k
  linarith only [h,k,gain]

theorem large_rise {L a b : ℝ} (big : log 23 ≤ L)
    (l : log (3/2) ≤ a) (ab : a ≤ b) (r : b ≤ log 2 + 1/100) :
    (b-a)/200 ≤ W L b-W L a := by
  have e : exp (1/150) ≤ 150/149 := by
    have k := Real.add_one_le_exp (-(1/150))
    rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)] at k
    linarith only [k]
  have hi : exp (2*b/3) ≤ 8/5 := by
    have v := Real.exp_le_exp.mpr (show 2*b/3 ≤ 2*log 2/3+1/150 by linarith only [r])
    rw [Real.exp_add] at v
    exact v.trans ((mul_le_mul exp_two.2 e (Real.exp_pos _).le (by norm_num)).trans (by norm_num))
  have z : sig (2*b/3) ≤ 8/13 := sig_bound (by linarith only [hi])
  apply rise ab
  linarith only [z,gain_slope big l,qlo]

theorem left_wire {L c : ℝ} (big : log 23 ≤ L) (l : 0 ≤ c) (r : c < log 2) :
    W L c < W L (log 2) := by
  have m : log (3/2) ≤ log 2 := Real.log_le_log (by norm_num) (by norm_num)
  rcases le_total c (log (3/2)) with a|a
  · linarith only [small_rise big l a,large_rise big le_rfl m (by linarith only : log 2 ≤ log 2+1/100),r]
  linarith only [large_rise big a r.le (by linarith only : log 2 ≤ log 2+1/100),r]

theorem real_margin {L : ℝ} (big : log 23 ≤ L) :
    W L (log 2) + 1/200000 < W L (log 2 + 1/100) := by
  have m : log (3/2) ≤ log 2 := Real.log_le_log (by norm_num) (by norm_num)
  have r : log 2 ≤ log 2+1/100 := by linarith only
  linarith only [large_rise big m r le_rfl]

end Proof.Cutoff
