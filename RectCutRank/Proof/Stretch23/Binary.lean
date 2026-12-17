import RectCutRank.Proof.Stretch23.Classification

/-!
# The isolated binary optimum at aspect two

Write L = log 2. A vertical log-rank difference at most L cannot compete.
Above L the larger input has all four sites full by integrality. The tangent
at the mean of the two full matchings then charges for every band shortfall.
This argument uses no enumeration of binary tensors.
-/

namespace Proof.Cutoff

open Spec Real Aspect

private theorem site_upper : lens (log 2) < 3/50 := by
  have h : log (9/8) < 3/25 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 3)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have e : log (9/8) = 2*lens (log 2) := by
    rw [lens_formula,softplus,Real.exp_log (by norm_num)]
    rw [show (9/8:ℝ) = (1+2)^2/2^3 by norm_num,Real.log_div (by norm_num) (by norm_num),
      Real.log_pow,Real.log_pow]
    push_cast
    ring
  linarith only [h,e]

private theorem band_lower : 11/50 < lens (2*log 2) := by
  rw [lens,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),Real.cosh_eq,
    Real.exp_neg,Real.exp_log (by norm_num),Real.lt_log_iff_exp_lt (by norm_num)]
  refine lt_of_le_of_lt (Real.exp_bound' (by norm_num) (by norm_num) (by decide : 0 < 5)) ?_
  norm_num [Finset.sum_range_succ,Nat.factorial]

private theorem mean_upper : 3*lens (2*log 2/3) < 9/100 := by
  have h : (1+exp (2*log 2/3))^3 ≤ (1+15875/10000:ℝ)^3 :=
    pow_le_pow_left₀ (by positivity) (add_le_add le_rfl exp_two.2) _
  have k := Real.log_le_sub_one_of_pos (show 0 < (1+exp (2*log 2/3))^3/2^4 by positivity)
  rw [Real.log_div (by positivity) (by norm_num),Real.log_pow,Real.log_pow] at k
  push_cast at k
  rw [lens_formula,softplus]
  linarith only [k,h]

private theorem full_value :
    W (log 2) (log 2) = p*lens (2*log 2)+q*lens (2*log 2)-3*lens (2*log 2/3) := by
  rw [wire_center,← two_mul,sub_self,lens_zero,mul_zero,zero_add]

variable {x y : CutProfile}

private theorem short_binary (ax : RectRealFaceRelaxation (log 2) x)
    (ay : RectRealFaceRelaxation (log 2) y)
    (dir : y 5 ≤ x 5) (small : x 5-y 5 ≤ log 2) : E_2 2 x y + 1/1000 < W (log 2) (log 2) := by
  have lp : 0 < log 2 := Real.log_pos (by norm_num)
  obtain ⟨_,r,h⟩ := radius_sites ax ay
  have sites : moment x y ≤ 2*lens (log 2) := by
    apply le_of_mul_le_mul_left _ lp
    linarith only [h,mul_le_mul_of_nonneg_right r (lens_nonneg (log 2))]
  rw [centered,full_value]
  linarith only [mul_le_mul_of_nonneg_left (band_cost ax ay) ppos.le,
    mul_le_mul_of_nonneg_left sites Spos.le,
    mul_le_mul_of_nonneg_left (lens_mono (sub_nonneg.mpr dir) small) qpos.le,
    mul_lt_mul_of_pos_left site_upper Spos,mul_lt_mul_of_pos_left site_upper qpos,
    mul_lt_mul_of_pos_left band_lower qpos,mean_upper,lens_nonneg (tilt x y),Sq,qlo]

/-- Each positive binary site log is log 2. Thus on a long vertical band all
four site differences are nonnegative and their lens costs are small. -/
private theorem site_drift (ax : RectRealFaceRelaxation (log 2) x)
    (ay : RectRealFaceRelaxation (log 2) y)
    (ix : Rigid x) (big : log 2 < x 5-y 5) :
    0 ≤ drift x y ∧ moment x y ≤ drift x y/10 := by
  have yp := (band_bounds ay).2.2.1
  have lp : 0 < log 2 := Real.log_pos (by norm_num)
  have step {i} (a : x i ∈ Set.Icc 0 (log 2)) (b : y i ∈ Set.Icc 0 (log 2)) (p : 0 < x i) :
      0 ≤ x i-y i ∧ lens (x i-y i) ≤ (x i-y i)/10 := by
    have eq : x i = log 2 := a.2.eq_or_lt.resolve_right fun lt => p.ne' (unit_of_small (ix.1 i) lt)
    have lo : 0 ≤ x i-y i := by linarith only [eq,b.2]
    refine ⟨lo,?_⟩
    apply le_of_mul_le_mul_left _ lp
    linarith only [slope lo (show x i-y i ≤ log 2 by linarith only [a.2,b.1]),
      mul_le_mul_of_nonneg_left (show lens (log 2) ≤ log 2/10 by linarith only [site_upper,log_two.1]) lo]
  obtain ⟨⟨a,b,c,d⟩,_,_,bc,da⟩ := ax
  obtain ⟨e,f,g,h⟩ := ay.1
  obtain ⟨i,j⟩ := step a e (by linarith only [da.2,d.2,yp,big])
  obtain ⟨k,l⟩ := step b f (by linarith only [bc.2,c.2,yp,big])
  obtain ⟨m,n⟩ := step c g (by linarith only [bc.2,b.2,yp,big])
  obtain ⟨o,r⟩ := step d h (by linarith only [da.2,a.2,yp,big])
  unfold drift moment total
  exact ⟨by linarith only [i,k,m,o],by linarith only [j,l,n,r]⟩

/-- The cost of both band shortfalls is at least 1/50 per log unit. -/
private theorem long_binary (ax : RectRealFaceRelaxation (log 2) x)
    (ay : RectRealFaceRelaxation (log 2) y)
    (ix : Rigid x) (big : log 2 < x 5-y 5) :
    E_2 2 x y + ((2*log 2+(x 4-y 4))+(2*log 2-(x 5-y 5)))/50 ≤ W (log 2) (log 2) := by
  let a := sig (2*log 2/3)-1/2
  have al : 1/10 ≤ a := by unfold a; linarith only [sig_two.1]
  have ah : a ≤ 3/25 := by unfold a; linarith only [sig_two.2]
  obtain ⟨d,j⟩ := site_drift ax ay ix big
  obtain ⟨xp,_,_,xv,_⟩ := band_bounds ax
  obtain ⟨_,yu,yp,_⟩ := band_bounds ay
  have hu : 0 ≤ 2*log 2+(x 4-y 4) := by linarith only [xp,yu]
  have hv : 0 ≤ 2*log 2-(x 5-y 5) := by linarith only [yp,xv]
  have up : 1/50 ≤ a*p :=
    (show (1:ℝ)/50 = 1/10*(1/5) by norm_num).le.trans
      (mul_le_mul al (by linarith only [Sp,Sq,qlo]) (by norm_num) (by linarith only [al]))
  have vq : 1/50 ≤ (1/6-a)*q := by
    have h := mul_le_mul (show 1/25 ≤ 1/6-a by linarith only [ah])
      (show 1 ≤ q by linarith only [qlo]) zero_le_one (by linarith only [ah])
    linarith only [h]
  have rise : (2*log 2-(x 5-y 5))/6 ≤ lens (2*log 2)-lens (x 5-y 5) := by
    have s := sig_mono big.le
    rw [show sig (log 2) = 2/3 by rw [sig,Real.exp_log (by norm_num)]; norm_num] at s
    linarith only [lens_tangent (x 5-y 5) (2*log 2),mul_le_mul_of_nonneg_right s hv]
  have sites : moment x y ≤ a*drift x y := by
    linarith only [j,mul_le_mul_of_nonneg_right al d]
  have tilt_cost : a*(S*drift x y + p*(2*log 2+(x 4-y 4)) - q*(2*log 2-(x 5-y 5))) ≤
      3*(lens (tilt x y)-lens (2*log 2/3)) := by
    have e : S*drift x y + p*(2*log 2+(x 4-y 4)) - q*(2*log 2-(x 5-y 5)) =
        3*(tilt x y-2*log 2/3) := by
      linarith only [tilt_eq x y,congrArg (· * log 2) Sq,congrArg (· * log 2) Sp]
    rw [e]
    unfold a
    linarith only [lens_tangent (2*log 2/3) (tilt x y)]
  rw [centered,full_value]
  linarith only [tilt_cost,mul_le_mul_of_nonneg_left sites Spos.le,
    mul_le_mul_of_nonneg_left (band_cost ax ay) ppos.le,mul_le_mul_of_nonneg_left rise qpos.le,
    mul_le_mul_of_nonneg_right up hu,mul_le_mul_of_nonneg_right vq hv]

private theorem saturated {z : ℝ} (int : ∃ n : ℕ, exp z = n)
    (hi : z ≤ 2*log 2) (lo : 2*log 2-z ≤ 1/20) : z = 2*log 2 := by
  obtain ⟨n,e⟩ := int
  have four : exp (2*log 2) = 4 := by
    rw [two_mul,Real.exp_add,Real.exp_log (by norm_num)]
    norm_num
  refine hi.eq_or_lt.resolve_right fun lt => ?_
  have h := Real.exp_lt_exp.mpr lt
  rw [e,four] at h
  have small : n < 4 := by exact_mod_cast h
  have k : exp z ≤ 3 := e.le.trans (by exact_mod_cast (show n ≤ 3 by omega))
  have a := Real.log_le_sub_one_of_pos (Real.exp_pos (z-2*log 2))
  rw [Real.log_exp,Real.exp_sub,four] at a
  linarith only [lo,a,k]

private theorem binary_orient (ax : RectRealFaceRelaxation (log 2) x)
    (ay : RectRealFaceRelaxation (log 2) y)
    (ix : Rigid x) (iy : Rigid y) (dir : y 5 ≤ x 5)
    (near : W (log 2) (log 2) ≤ E_2 2 x y + 1/1000) : Winner (log 2) x y := by
  have big : log 2 < x 5-y 5 :=
    lt_of_not_ge fun h => near.not_gt (short_binary ax ay dir h)
  have cost := long_binary ax ay ix big
  obtain ⟨xp,_,_,xv,_⟩ := band_bounds ax
  obtain ⟨_,yu,yp,_⟩ := band_bounds ay
  have a := unit_of_small (ix.1 4) (by linarith only [near,cost,yp,xv,yu,log_two.1])
  have b := unit_of_small (iy.1 5) (by linarith only [near,cost,xp,xv,yu,log_two.1])
  have c := saturated (iy.1 4) yu (by linarith only [near,cost,xp,xv,yp])
  have d := saturated (ix.1 5) xv (by linarith only [near,cost,xp,yu,yp])
  obtain ⟨r,s⟩ := full_profiles ax ay (by rw [a,c,zero_sub]) (by rw [d,b,sub_zero])
  exact ⟨.inl r,s⟩

/-- Binary rigidity, including a uniform gap for all other rank pairs. -/
theorem solve_binary {X Y : Shape} (hx : Fits 2 X) (hy : Fits 2 Y) :
    E_2 2 (logs X) (logs Y) ≤ W (log 2) (log 2) ∧
    (E_2 2 (logs X) (logs Y) = W (log 2) (log 2) ↔
      Winner (log 2) (logs X) (logs Y) ∨ Winner (log 2) (logs Y) (logs X)) ∧
    (¬ (Winner (log 2) (logs X) (logs Y) ∨ Winner (log 2) (logs Y) (logs X)) →
      E_2 2 (logs X) (logs Y) + 1/1000 < W (log 2) (log 2)) := by
  obtain ⟨ax,ix⟩ := pin.1 _ _ hx
  obtain ⟨ay,iy⟩ := pin.1 _ _ hy
  norm_num only [Nat.cast_ofNat] at ax ay
  have sym := (localize.1 (logs X) (logs Y)).2
  have near (h : W (log 2) (log 2) ≤ E_2 2 (logs X) (logs Y) + 1/1000) :
      Winner (log 2) (logs X) (logs Y) ∨ Winner (log 2) (logs Y) (logs X) := by
    rcases le_total (logs Y 5) (logs X 5) with dir|dir
    · exact .inl (binary_orient ax ay ix iy dir h)
    rw [sym] at h
    exact .inr (binary_orient ay ax iy ix dir h)
  have value (h : Winner (log 2) (logs X) (logs Y) ∨ Winner (log 2) (logs Y) (logs X)) :
      E_2 2 (logs X) (logs Y) = W (log 2) (log 2) :=
    h.elim winner_value (fun w => sym.trans (winner_value w))
  exact ⟨le_of_not_gt fun h => h.ne (value (near (by linarith only [h]))).symm,
    ⟨fun h => near (by linarith only [h]),value⟩,fun h => lt_of_not_ge (mt near h)⟩

end Proof.Cutoff
