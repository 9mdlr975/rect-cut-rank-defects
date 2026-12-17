import RectCutRank.Proof.Stretch23.Locate

namespace Proof.Cutoff

open Spec Real Aspect

private theorem site_cost {L a b : ℝ} (ha : a ≤ L) (hb : L-log 2 ≤ b) (ub : b ≤ L) :
    -(2/3)*(L-b) ≤ softplus (a-L)-softplus (a-b) := by
  have z := sig_mono (show a-b ≤ log 2 by linarith only [ha,hb])
  have e : sig (a-b) ≤ 2/3 := z.trans_eq (by rw [sig,Real.exp_log (by norm_num)]; norm_num)
  linarith only [tangent (a-b) (a-L),
    mul_le_mul_of_nonneg_right e (sub_nonneg.mpr ub)]

/-- Extending both perpendicular wires to the dimension cap is strictly
profitable unless neither has any slack. -/
theorem extend_full {L a k b e : ℝ} (big : log 23 ≤ L)
    (ha : a ≤ L) (hk : k ≤ L) (hb : b ≤ L) (he : e ≤ L)
    (near : 2*L-(b+e) < log 2) (lo : log 2 ≤ a+k-L) :
    ((L-b)+(L-e))/20 ≤ chart a k L L-chart a k b e := by
  have lb : L-log 2 ≤ b := by linarith only [near,he]
  have le : L-log 2 ≤ e := by linarith only [near,hb]
  have band : sig (-(b+e)) ≤ 1/5 := by
    have z : -(b+e) ≤ -(log 2+log 2) := by linarith only [big,log23_three,near,log_two.2]
    refine le_trans (sig_mono z) ?_
    rw [sig,Real.exp_neg,Real.exp_add,Real.exp_log (by norm_num)]
    norm_num
  let t := (2*(a+k)-(L+L))/3
  have ht : 61/100 ≤ sig t := by
    have step : 2*log 2/3 ≤ t := by unfold t; linarith only [lo]
    linarith only [sig_mono step,sig_two.1]
  let u := (L-b)+(L-e)
  have up : 0 ≤ u := add_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr he)
  have sites := add_le_add (add_le_add (site_cost ha lb hb) (site_cost ha le he))
    (add_le_add (site_cost hk le he) (site_cost hk lb hb))
  have margin : 1/20 ≤ sig t-2*s*(2/3)-p*sig (-(b+e)) := by
    have h1 : 2*s+p=1 := Sp
    have h2 : 2*s+q=2 := Sq
    linarith only [ht,mul_le_mul_of_nonneg_left band ppos.le,h1,h2,qlo]
  have h := mul_le_mul_of_nonneg_right margin up
  have step := tangent t ((2*(a+k)-(b+e))/3)
  unfold t at h step
  unfold u at h
  unfold chart
  linarith only [h,step,mul_le_mul_of_nonneg_left sites spos.le,
    mul_le_mul_of_nonneg_left (tangent (-(b+e)) (-(L+L))) ppos.le]

/-- At fixed sum, spreading the two parallel wires only increases
the convex part of the price. -/
theorem spread {L a k : ℝ} (ka : k ≤ a) (large : log 3 ≤ k) :
    chart a k L L ≤ chart (a+k-log 3) (log 3) L L := by
  have more := mul_le_mul_of_nonneg_right (sig_mono (sub_le_sub_right ka L)) (sub_nonneg.mpr large)
  have site : softplus (a-L)+softplus (k-L) ≤
      softplus (a+k-log 3-L)+softplus (log 3-L) := by
    linarith only [more,tangent (a-L) (a+k-log 3-L),tangent (k-L) (log 3-L)]
  unfold chart
  rw [sub_add_cancel]
  linarith only [mul_le_mul_of_nonneg_left site spos.le]

/-- At short-wire size three the remaining long wire can be extended
to L. The resulting value is already strictly below the size-two value. -/
theorem extend_three {L A : ℝ} (big : log 23 ≤ L)
    (lo : L+log 2 ≤ A+log 3) (hi : A ≤ L) :
    chart A (log 3) L L ≤ W L (log 3) := by
  have a : 2/5 ≤ sig (A-L) := by
    have step : log (2/3) ≤ A-L := by
      rw [Real.log_div (by norm_num) (by norm_num)]
      linarith only [lo]
    refine le_trans ?_ (sig_mono step)
    rw [sig,Real.exp_log (by norm_num)]
    norm_num
  have b : 46/47 ≤ sig (A+log 3) := by
    have step : log 23 + log 2 ≤ A+log 3 := by linarith only [big,lo]
    refine le_trans ?_ (sig_mono step)
    rw [sig,Real.exp_add,Real.exp_log (by norm_num),Real.exp_log (by norm_num)]
    norm_num
  have c : sig (2*log 3/3) ≤ 21/31 := sig_bound (by linarith only [exp_three.2])
  have coef : 0 ≤ S*sig (A-L)+q*sig (A+log 3)-2*sig (2*log 3/3) := by
    linarith only [mul_le_mul_of_nonneg_left a Spos.le,mul_le_mul_of_nonneg_left b qpos.le,
      c,Sq,qlo]
  have paid := mul_nonneg coef (sub_nonneg.mpr hi)
  unfold S at paid
  unfold W chart
  rw [show (2*(L+log 3)-(L+L))/3 = 2*log 3/3 by ring]
  linarith only [paid,mul_le_mul_of_nonneg_left (tangent (A-L) (L-L)) spos.le,
    mul_le_mul_of_nonneg_left (tangent (A+log 3) (L+log 3)) qpos.le,
    tangent (2*log 3/3) ((2*(A+log 3)-(L+L))/3)]

theorem chart_rigid {L a k b e : ℝ} (big : log 23 ≤ L)
    (ha : a ≤ L) (ka : k ≤ a) (hb : b ≤ L) (he : e ≤ L)
    (near : 2*L-(b+e) < log 2) (lo : log 2 ≤ a+k-L) (hi : a+k-L < log 3)
    (ik : ∃ n : ℕ, exp k = n) (win : W L (log 2) ≤ chart a k b e) :
    a = L ∧ k = log 2 ∧ b = L ∧ e = L := by
  have paid := extend_full big ha (ka.trans ha) hb he near lo
  rcases two_or_more ik (by linarith only [lo,ha]) with h|h
  · have eq : a = L := by linarith only [lo,h,ha]
    have best : chart a k L L = W L (log 2) := by rw [eq,h]; rfl
    exact ⟨eq,h,by linarith only [best,paid,win,hb,he],by linarith only [best,paid,win,hb,he]⟩
  have lose : chart a k L L < W L (log 2) :=
    (spread ka h).trans_lt ((extend_three big (by linarith only [lo])
      (by linarith only [hi])).trans_lt (three_loses big))
  linarith only [lose,paid,win,hb,he]

end Proof.Cutoff
