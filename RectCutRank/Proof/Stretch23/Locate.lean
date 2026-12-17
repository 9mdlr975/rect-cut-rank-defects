import RectCutRank.Proof.Stretch23.Projection
import RectCutRank.Proof.Stretch23.Increase
import RectCutRank.Proof.Stretch23.Decrease
import RectCutRank.Proof.Stretch23.Peak

namespace Proof.Cutoff

open Spec Real Aspect

private theorem budget {L c T u v : ℝ} (big : log 23 ≤ L) (l : 0 ≤ c) (r : c ≤ L)
    (up : 0 ≤ u) (vp : 0 ≤ v) (mean : 2*c+p*u+S*v ≤ 3*T)
    (pay : W L (log 2) ≤ W L c-3*(lens T-lens (2*c/3))) :
    log 2 ≤ c ∧ c < log 3 ∧ u+v < log 2 := by
  have rise : 2*c/3 ≤ T :=
    by linarith only [mean,mul_nonneg ppos.le up,mul_nonneg Spos.le vp]
  have gap := lens_mono (by positivity) rise
  have atLeast : W L (log 2) ≤ W L c := by linarith only [pay,gap]
  have lo : log 2 ≤ c := le_of_not_gt (fun bad => atLeast.not_gt (left_wire big l bad))
  have hi : c < log 3 := lt_of_not_ge (fun bad => atLeast.not_gt (right_wire big bad r))
  have d : 1/10 ≤ sig (2*c/3)-1/2 := by
    linarith only [sig_two.1,sig_mono (show 2*log 2/3 ≤ 2*c/3 by linarith only [lo])]
  have cost : (u+v)/5 ≤ 3*T-2*c := by
    have p5 : 1/5 ≤ p := by linarith only [Sq,Sp,qlo]
    have s5 : 1/5 ≤ S := by linarith only [Sq,qhi]
    linarith only [mean,mul_le_mul_of_nonneg_right p5 up,mul_le_mul_of_nonneg_right s5 vp]
  refine ⟨lo,hi,?_⟩
  linarith only [peak big lo hi.le,pay,cost,lens_tangent (2*c/3) T,
    mul_le_mul_of_nonneg_right d (sub_nonneg.mpr rise),log_two.1]

/-- A contender must use the favorable orientation. Its two low log ranks
and the slack in the large horizontal rank together cost less than log 2. -/
theorem locate {L : ℝ} {x y : CutProfile} (big : log 23 ≤ L)
    (ax : RectRealFaceRelaxation L x) (ay : RectRealFaceRelaxation L y)
    (dir : y 5 ≤ x 5) (win : W L (log 2) ≤ E_2 2 x y) :
    log 2 ≤ x 5-y 5-L ∧ x 5-y 5-L < log 3 ∧ 2*L+(x 4-y 4)+y 5 < log 2 := by
  have high := (left_wire big le_rfl (by linarith only [log_two.1])).trans_le win
  have ord : total x ≤ total y :=
    le_of_not_gt fun h => high.not_ge (reverse_bound big ax ay dir h.le)
  have long : L < x 5-y 5 :=
    lt_of_not_ge fun h => high.not_ge (short_bound big ax ay dir ord h)
  obtain ⟨a,_,_,b,_⟩ := band_bounds ax
  obtain ⟨_,k,m,_⟩ := band_bounds ay
  obtain ⟨mean,pay⟩ := projection ax ay ord
    (show x 5-y 5=L+(x 5-y 5-L) by ring)
  exact budget big (sub_nonneg.mpr long.le) (by linarith only [m,b])
    (by linarith only [a,k]) m mean (win.trans pay)

theorem unit_of_small {z : ℝ} (i : ∃ n : ℕ, exp z = n) (h : z < log 2) : z = 0 := by
  obtain ⟨n,e⟩ := i
  have l : 0 < n := Nat.cast_pos.mp (e ▸ Real.exp_pos z)
  have u : exp z < 2 := (Real.lt_log_iff_exp_lt (by norm_num)).mp h
  rw [e] at u
  have n2 : n < 2 := by exact_mod_cast u
  apply Real.exp_injective
  rw [e,show n=1 by omega,Nat.cast_one,Real.exp_zero]

theorem two_or_more {z : ℝ} (i : ∃ n : ℕ, exp z = n) (l : log 2 ≤ z) :
    z = log 2 ∨ log 3 ≤ z := by
  obtain ⟨n,e⟩ := i
  have lo : 2 ≤ exp z := (Real.log_le_iff_le_exp (by norm_num)).mp l
  rw [e] at lo
  have n2 : 2 ≤ n := by exact_mod_cast lo
  rcases n2.eq_or_lt with h|h
  · exact .inl (Real.exp_injective (by rw [e,← h,Nat.cast_ofNat,Real.exp_log (by norm_num)]))
  right
  rw [Real.log_le_iff_le_exp (by norm_num),e]
  exact_mod_cast (show 3 ≤ n by omega)

end Proof.Cutoff
