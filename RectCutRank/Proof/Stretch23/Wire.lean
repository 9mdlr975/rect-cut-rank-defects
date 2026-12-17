import RectCutRank.Proof.Stretch23.Bounds
import RectCutRank.Proof.Localization

namespace Proof.Cutoff

open Spec Real Aspect Set

/-- The full perpendicular wire paired with a row of log lengths L and c. -/
noncomputable def W (L c : ℝ) := chart L c L L

theorem wire_formula (L c : ℝ) :
    W L c = S*(softplus 0+softplus (c-L))+p*softplus (-(2*L))+
      q*softplus (L+c)-3*softplus (2*c/3) := by
  unfold W chart S
  rw [sub_self,show (2*(L+c)-(L+L))/3 = 2*c/3 by ring,show L+L = 2*L by ring]
  ring

theorem wire_delta (L a b : ℝ) :
    W L b-W L a = S*(softplus (b-L)-softplus (a-L))+
      q*(softplus (L+b)-softplus (L+a))-3*(softplus (2*b/3)-softplus (2*a/3)) := by
  rw [wire_formula,wire_formula]
  ring

theorem wire_center (L c : ℝ) :
    W L c = S*lens (2*L-(L+c))+p*lens (2*L)+q*lens (L+c)-3*lens (2*c/3) := by
  rw [wire_formula,show 2*L-(L+c)=-(c-L) by ring,lens_neg,← lens_neg (2*L)]
  simp only [lens_formula]
  rw [show softplus 0 = log 2 by norm_num [softplus]]
  linarith only [congrArg (· * L) Sq,congrArg (· * L) Sp,
    congrArg (· * c) Sq,congrArg (· * log 2) Sq,congrArg (· * log 2) Sp]

theorem wire_zero (L : ℝ) : W L 0 = 2*lens L+p*lens (2*L) := by
  rw [wire_center,add_zero,show 2*L-L=L by ring,mul_zero,zero_div,lens_zero]
  linarith only [congrArg (· * lens L) Sq]

theorem row_value (a c b e : ℝ) : E_2 2 (row a c) (other b e) = chart a c b e := by
  have price : tilt (row a c) (other b e) = (2*(a+c)-(b+e))/3 := by
    change (s*(a-b+(a-e)+(c-e)+(c-b))+p*(0-(b+e))+q*(a+c-0))/3 = _
    have h1 : 2*s+p=1 := Sp
    have h2 : 2*s+q=2 := Sq
    linarith only [congrArg (· * (a+c)) h2,congrArg (· * (b+e)) h1]
  rw [(localize.1 _ _).1,value,price]
  change s*(softplus (a-b)+softplus (a-e)+softplus (c-e)+softplus (c-b))+
    p*softplus (0-(b+e))+q*softplus (a+c-0)-3*softplus _ = _
  rw [zero_sub,sub_zero]
  rfl

theorem row_flip (a c b e : ℝ) : chart c a b e = chart a c b e := by
  unfold chart
  rw [add_comm c a]
  ring

/-- Two tangents at d = 23 control both ratios together for all d ≥ 23. -/
theorem ratios {d : ℝ} (hd : 23 ≤ d) :
    S*log ((d+3)/(d+2))+q*log ((1+3*d)/(1+2*d)) ≤
      S*log (26/25)+q*log (70/47) := by
  have dp : 0 < d := by linarith only [hd]
  have bound (x a : ℝ) (hx : 0 < x) (ha : 0 < a) :
      log x - log a ≤ x/a-1 := by
    rw [← Real.log_div hx.ne' ha.ne']
    exact Real.log_le_sub_one_of_pos (by positivity)
  have first := bound ((d+3)/(d+2)) (26/25) (by positivity) (by norm_num)
  have second := bound ((1+3*d)/(1+2*d)) (70/47) (by positivity) (by norm_num)
  have pay : q*((1+3*d)/(1+2*d)/(70/47)-1) ≤ -S*((d+3)/(d+2)/(26/25)-1) := by
    have coeff : q*26*(d+2) ≤ S*70*(1+2*d) := by
      have a : q ≤ 5/4 := by linarith only [qhi]
      have b : 3/4 ≤ S := by linarith only [Sq,qhi]
      linarith only [hd,a,b,mul_le_mul_of_nonneg_right a dp.le,
        mul_le_mul_of_nonneg_right b dp.le]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right coeff (sub_nonneg.mpr hd)]
  linarith only [pay,mul_le_mul_of_nonneg_left first Spos.le,
    mul_le_mul_of_nonneg_left second qpos.le]

theorem three_delta (L : ℝ) :
    W L (log 3) - W L (log 2) =
      S*log ((exp L+3)/(exp L+2)) + q*log ((1+3*exp L)/(1+2*exp L)) -
        3*(softplus (2*log 3/3) - softplus (2*log 2/3)) := by
  let d := exp L
  have dp : 0 < d := Real.exp_pos _
  have sites : softplus (log 3-L) - softplus (log 2-L) = log ((d+3)/(d+2)) := by
    unfold softplus
    rw [← Real.log_div (by positivity) (by positivity),Real.exp_sub,Real.exp_sub,
      Real.exp_log (by norm_num),Real.exp_log (by norm_num)]
    change log ((1+3/d)/(1+2/d)) = _
    congr 1
    field_simp
  have vertical : softplus (L+log 3) - softplus (L+log 2) = log ((1+3*d)/(1+2*d)) := by
    unfold softplus
    rw [← Real.log_div (by positivity) (by positivity),Real.exp_add,Real.exp_add,
      Real.exp_log (by norm_num),Real.exp_log (by norm_num)]
    unfold d
    rw [mul_comm (exp L),mul_comm (exp L)]
  rw [wire_delta,sites,vertical]

theorem three_loses {L : ℝ} (big : log 23 ≤ L) : W L (log 3) < W L (log 2) := by
  have hd : 23 ≤ exp L := (Real.log_le_iff_le_exp (by norm_num)).mp big
  apply sub_neg.mp
  rw [three_delta]
  obtain ⟨a,b,c⟩ := crossover_logs
  linarith only [ratios hd,mul_lt_mul_of_pos_left a Spos,
    mul_lt_mul_of_pos_left b qpos,c,Sq,qlo,qhi]

end Proof.Cutoff
