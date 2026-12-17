import RectCutRank.Spec.Headlines
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Proof

open Spec Real Set Filter Topology

/- Localization by a logistic tilt and convergence of every maximizing selection. -/
theorem RectangleSpectralAsymptotics : Spec.RectangleSpectralAsymptotics := by
  intro R hr
  change 1 < R at hr
  let W := R+1
  let S := 2*rectSiteWeight R
  let p := rectHorizWeight R
  let q := rectVertWeight R
  let a := rectAsympAlpha R
  let b := 1-rectAsympAlpha R
  let c := rectAsympCenter R
  let o := rectAsympShift R
  let K := rectAsympBudget R
  let g := rectAsympSpeed R
  have rp : 0 < R := zero_lt_one.trans hr
  have wp : 0 < W := by unfold W; positivity
  have sq := Real.sq_sqrt (by positivity : 0 ≤ 1+R^2)
  have se : S = 1+R-√(1+R^2) := by unfold S rectSiteWeight; ring
  have pp : 0 < p := sub_pos.mpr ((Real.lt_sqrt rp.le).mpr (by linarith))
  have qp : 0 < q := sub_pos.mpr ((Real.lt_sqrt zero_le_one).mpr (by linarith only [sq_pos_of_pos rp]))
  have sp : 0 < S := by rw [se,sub_pos]; nlinarith only [sq,rp]
  have h : p+S=1 := by rw [se]; unfold p rectHorizWeight; ring
  have k : q+S=R := by rw [se]; unfold q rectVertWeight; ring
  have law : 2*S+p+q=W := by unfold W; linarith only [h,k]
  have l2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have ap : 0 < a := div_pos qp rp
  have ar : a*R = q := div_mul_cancel₀ _ rp.ne'
  have br : b*R = S := by change (1-a)*R = S; linarith only [ar,k]
  have bp : 0 < b := pos_of_mul_pos_left (br.symm ▸ sp) rp.le
  have ab : a+b=1 := by unfold a b; ring
  have cp : 0 < c := div_pos (by norm_num) rp
  have cr : c*R=2 := div_mul_cancel₀ _ rp.ne'
  have cl : c < 2 := (div_lt_iff₀ rp).mpr (by linarith only [hr])
  have speedp : 0 < g := by
    refine lt_min (lt_min zero_lt_one cp) (lt_min (sub_pos.mpr cl) ?_)
    split
    · exact zero_lt_one
    next e =>
      apply abs_pos.mpr
      change 1-c ≠ 0
      intro he
      apply e
      linarith only [cr,congrArg (· * R) he]
  have kp : 0 < K := add_pos_of_pos_of_nonneg
    (div_pos (by positivity) (lt_min qp sp)) (abs_nonneg _)
  have formula (z : ℝ) : lens z = log (exp z + 1) - z/2 - log 2 := by
    have e : exp z + 1 = 2 * exp (z/2) * cosh (z/2) := by
      have h : exp z = exp (z/2) * exp (z/2) := by rw [← Real.exp_add, add_halves]
      rw [h, Real.cosh_eq, Real.exp_neg]
      field_simp
    rw [e, Real.log_mul (by positivity) (Real.cosh_pos _).ne',
      Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, lens]
    ring
  let θ (y : ℝ) := exp y/(1+exp y)
  let J (y : ℝ) := a*y-log (1+exp y)
  let best := a*log a+b*log b
  let z := log (q/S)
  have tp (y) : 0 < θ y := by unfold θ; positivity
  have ct (y) : 1-θ y = 1/(1+exp y) := by unfold θ; field_simp; ring
  have cp' (y) : 0 < 1-θ y := by rw [ct]; positivity
  have jo (y : ℝ) : J y = a*log (θ y)+b*log (1-θ y) := by
    rw [ct,Real.log_div one_ne_zero (by positivity),Real.log_one]
    unfold J θ
    rw [Real.log_div (by positivity) (by positivity),Real.log_exp]
    linarith only [congrArg (· * log (1+exp y)) ab]
  have peak : J z = best := by
    have eq : θ z = a := by
      unfold θ z a rectAsympAlpha
      rw [Real.exp_log (div_pos qp sp)]
      change q/S/(1+q/S) = q/R
      rw [← k]
      field_simp
      ring
    rw [jo,eq]
  have rel (x y : ℝ) (xp : 0 < x) (yp : 0 < y) (lx : x ≤ 1) (ly : y ≤ 1) :
      y*(log x-log y) ≤ x-y-(x-y)^2/4 := by
    have u := Real.sqrt_pos_of_pos xp
    have v := Real.sqrt_pos_of_pos yp
    have sx := Real.sq_sqrt xp.le
    have sy := Real.sq_sqrt yp.le
    have t := Real.log_le_sub_one_of_pos (div_pos u v)
    rw [Real.log_div u.ne' v.ne',Real.log_sqrt xp.le,Real.log_sqrt yp.le] at t
    have src : y*(√x/√y)=√x*√y := by
      calc
        _ = (√y)^2*(√x/√y) := congrArg (· * (√x/√y)) sy.symm
        _ = _ := by field_simp
    have s : √x+√y ≤ 2 := by
      linarith only [Real.sqrt_le_one.mpr lx,Real.sqrt_le_one.mpr ly]
    have m : (x-y)^2 ≤ 4*(√x-√y)^2 := by
      calc
        _ = (√x+√y)^2*(√x-√y)^2 := by rw [← mul_pow,show (√x+√y)*(√x-√y)=x-y by linarith only [sx,sy]]
        _ ≤ _ := mul_le_mul_of_nonneg_right
          ((pow_le_pow_left₀ (by positivity) s 2).trans_eq (by norm_num)) (by positivity)
    linarith only [m,sx,sy,mul_le_mul_of_nonneg_left t yp.le,src]
  have stable (y : ℝ) : J y + (θ y-a)^2/4 ≤ best := by
    have left := rel _ _ (tp y) ap (by linarith only [cp' y]) (by linarith only [ab,bp])
    have right := rel _ _ (cp' y) bp (by linarith only [tp y]) (by linarith only [ab,ap])
    rw [jo]
    unfold best
    linarith only [left,right,ab,sq_nonneg (1-θ y-b)]
  have top (y) : J y ≤ best := by linarith only [stable y,sq_nonneg (θ y-a)]
  let rem (x : ℝ) := log (1+exp (-x))
  let left (L v : ℝ) := min L (2*L-v)
  let right (L v : ℝ) := max 0 (L-v)
  let Y (L v : ℝ) := (R*v-2*L)/W
  let T (L v : ℝ) := S*rem (left L v)+S*rem (right L v)+p*rem (2*L)+q*rem v
  let gamma := if R ≤ 2 then S*log 2 else 0
  have delta : rectAsympOffset R = W*best + gamma := rfl
  have non (x) : 0 ≤ rem x := Real.log_nonneg (le_add_of_nonneg_right (Real.exp_pos _).le)
  have r0 : rem 0 = log 2 := by norm_num [rem]
  have r1 (x : ℝ) (p : 0 ≤ x) : rem x ≤ log 2 := by
    rw [← r0]
    exact Real.log_le_log (by positivity) (add_le_add_right (Real.exp_le_exp.mpr (neg_le_neg p)) _)
  have rt (x : ℝ) : rem x ≤ exp (-x) := by
    simpa only [add_sub_cancel_left] using Real.log_le_sub_one_of_pos
      (show 0 < 1+exp (-x) by positivity)
  have lensEq (x : ℝ) : lens x = x/2-log 2+rem x := by
    have h : exp x+1 = exp x*(1+exp (-x)) := by
      rw [Real.exp_neg]
      field_simp
    rw [formula,h,Real.log_mul (Real.exp_pos _).ne' (by positivity),Real.log_exp]
    unfold rem
    ring
  have identity (L v : ℝ) : rectSpectralCurve R L v = 2*a*L + W*J (Y L v) + T L v := by
    have sum : left L v + right L v = 2*L-v := by
      unfold left right
      rcases le_total L v with h|h
      · rw [min_eq_right (by linarith only [h]),max_eq_left (sub_nonpos.mpr h),add_zero]
      rw [min_eq_left (by linarith only [h]),max_eq_right (sub_nonneg.mpr h)]
      ring
    have middle : W * Y L v = R*v-2*L := mul_div_cancel₀ _ wp.ne'
    change S*(lens (left L v)+lens (right L v))+p*lens (2*L)+q*lens v-W*lens (Y L v) = _
    rw [lensEq,lensEq,lensEq (2*L),lensEq v,formula (Y L v),add_comm (exp _)]
    unfold J T
    linarith only [congrArg (· * S) sum,congrArg (· * L) h,congrArg (· * v) k,
      congrArg (· * log 2) law,middle,congrArg (· * a) middle,congrArg (· * v) ar]
  have lower (L v : ℝ) : 0 ≤ T L v :=
    add_nonneg (add_nonneg (add_nonneg (mul_nonneg sp.le (non _)) (mul_nonneg sp.le (non _)))
      (mul_nonneg pp.le (non _))) (mul_nonneg qp.le (non _))
  have upper (L v : ℝ) (lp : 0 ≤ L) (ok : v ∈ Icc 0 (2*L)) : T L v ≤ W*log 2 := by
    have g := r1 (left L v) (le_min lp (sub_nonneg.mpr ok.2))
    have b := r1 (right L v) (le_max_left _ _)
    unfold T
    linarith only [congrArg (· * log 2) law,mul_le_mul_of_nonneg_left g sp.le,
      mul_le_mul_of_nonneg_left b sp.le,mul_le_mul_of_nonneg_left (r1 (2*L) (by positivity)) pp.le,
      mul_le_mul_of_nonneg_left (r1 _ ok.1) qp.le]
  have widths (L : ℝ) (lp : 0 < L) (v : ℝ) (hv : IsCurveMaximizer R L v) :
      |v-c*L| ≤ K := by
    have hl : c*L ∈ Icc 0 (2*L) := ⟨(mul_pos cp lp).le,mul_le_mul_of_nonneg_right cl.le lp.le⟩
    have e : Y L (c*L) = 0 := by
      unfold Y
      rw [show R*(c*L)=2*L by linarith only [congrArg (· * L) cr],sub_self,zero_div]
    have z : J 0 = -log 2 := by norm_num [J]
    have low := hv.2 _ hl
    rw [identity,identity,e,z] at low
    have l : -(2*W*log 2) ≤ W*J (Y L v) := by
      linarith only [low,lower L (c*L),upper L v lp.le hv.1]
    have yl (y : ℝ) : J y ≤ a*y ∧ J y ≤ -(b*y) := by
      have h := Real.log_nonneg (show 1 ≤ 1+exp y from le_add_of_nonneg_right (Real.exp_pos _).le)
      have g := Real.log_le_log (Real.exp_pos y) (show exp y ≤ 1+exp y from le_add_of_nonneg_left zero_le_one)
      rw [Real.log_exp] at g
      unfold J
      constructor
      · exact sub_le_self _ h
      linarith only [g,congrArg (· * y) ab]
    have m : W*Y L v = R*v-2*L := mul_div_cancel₀ _ wp.ne'
    have f : q*c = 2*a := by rw [← ar]; linarith only [congrArg (· * a) cr]
    have e' : S*c = 2*b := by rw [← br]; linarith only [congrArg (· * b) cr]
    have left : q*(c*L-v) ≤ 2*W*log 2 := by
      linarith only [l,congrArg (· * a) m,congrArg (· * L) f,congrArg (· * v) ar,
        mul_le_mul_of_nonneg_left (yl (Y L v)).1 wp.le]
    have right : S*(v-c*L) ≤ 2*W*log 2 := by
      linarith only [l,congrArg (· * b) m,congrArg (· * L) e',congrArg (· * v) br,
        mul_le_mul_of_nonneg_left (yl (Y L v)).2 wp.le]
    have big : 2*W*log 2 ≤ min q S * K := by
      change 2*W*log 2 ≤ min q S * (2*W*log 2/min q S + |o|)
      rw [mul_add (min q S),mul_div_cancel₀ _ (lt_min qp sp).ne']
      exact le_add_of_nonneg_right (mul_nonneg (lt_min qp sp).le (abs_nonneg _))
    refine abs_le.mpr ⟨?_,?_⟩
    · have h := left.trans (big.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) kp.le))
      linarith only [le_of_mul_le_mul_left h qp]
    exact le_of_mul_le_mul_left (right.trans (big.trans
      (mul_le_mul_of_nonneg_right (min_le_right _ _) kp.le))) sp
  have trial : |o| ≤ K := le_add_of_nonneg_left (div_nonneg (by positivity) (lt_min qp sp).le)
  have room (L v : ℝ) (lp : 0 < L) (lg : K ≤ g*L) (side : |v-c*L| ≤ K) :
      0 ≤ g*L-K ∧ g*L-K ≤ left L v ∧ g*L-K ≤ v ∧ g*L-K ≤ 2*L ∧
      (R < 2 → right L v = 0) ∧ (2 < R → g*L-K ≤ right L v) := by
    have le : g ≤ 1 ∧ g ≤ c ∧ g ≤ 2-c ∧ g ≤ (if R=2 then 1 else |1-c|) :=
      ⟨(min_le_left _ _).trans (min_le_left _ _),(min_le_left _ _).trans (min_le_right _ _),
        (min_le_right _ _).trans (min_le_left _ _),(min_le_right _ _).trans (min_le_right _ _)⟩
    obtain ⟨lo,hi⟩ := abs_le.mp side
    have f := mul_le_mul_of_nonneg_right le.1 lp.le
    have h := mul_le_mul_of_nonneg_right le.2.1 lp.le
    have k := mul_le_mul_of_nonneg_right le.2.2.1 lp.le
    refine ⟨sub_nonneg.mpr lg,le_min (by linarith only [f,kp]) (by linarith only [hi,k]),
      by linarith only [h,lo],by linarith only [f,kp,lp],?_,?_⟩
    · intro a
      have big : 1 < c := (lt_div_iff₀ rp).mpr (by simpa only [one_mul] using a)
      have est := le.2.2.2
      rw [ite_eq_right a.ne,abs_of_neg (sub_neg.mpr big)] at est
      exact max_eq_left (by linarith only [mul_le_mul_of_nonneg_right est lp.le,lo,lg])
    intro a
    have small : c < 1 := (div_lt_iff₀ rp).mpr (by simpa only [one_mul] using a)
    have est := le.2.2.2
    rw [ite_eq_right a.ne',abs_of_pos (sub_pos.mpr small)] at est
    exact le_max_of_le_right (by linarith only [mul_le_mul_of_nonneg_right est lp.le,hi])
  have quality (L v : ℝ) (lp : 0 < L) (lg : K ≤ g*L) (hv : IsCurveMaximizer R L v) :
      0 ≤ rectSpectralCurve R L v-(2*a*L+rectAsympOffset R) ∧
      rectSpectralCurve R L v-(2*a*L+rectAsympOffset R) ≤ W*rectAsympError R L ∧
      (rectAsympRatio R L v-a)^2 ≤ 4*rectAsympError R L := by
    let w := c*L+o
    have ok : |w-c*L| ≤ K := by unfold w; rwa [add_sub_cancel_left]
    have v₀ := room L w lp lg ok
    have wz : Y L w = z := by
      unfold Y w o rectAsympShift
      change (R*(c*L+W/R*z)-2*L)/W = z
      rw [mul_add,show R*(c*L)=2*L by linarith only [congrArg (· * L) cr],
        ← mul_assoc R, mul_div_cancel₀ _ rp.ne',add_sub_cancel_left,mul_div_cancel_left₀ _ wp.ne']
    have wdomain : w ∈ Icc 0 (2*L) :=
      ⟨v₀.1.trans v₀.2.2.1,sub_nonneg.mp (v₀.1.trans
        (v₀.2.1.trans (min_le_right _ _)))⟩
    have wgood : gamma ≤ T L w := by
      unfold gamma
      split
      next le =>
        have empty : right L w = 0 := by
          rcases le.eq_or_lt with e|e
          · have co : c=1 := by linarith only [cr,congrArg (c * ·) e]
            have pos : 0 ≤ o := by
              have sq : 1 ≤ q := by linarith only [k,h,e,pp]
              have r : S ≤ q := by linarith only [pp,h,sq]
              exact mul_nonneg (div_pos wp rp).le (Real.log_nonneg ((one_le_div sp).mpr r))
            exact max_eq_left (by unfold w; rw [co,one_mul]; linarith only [pos])
          exact v₀.2.2.2.2.1 e
        unfold T
        rw [empty,r0]
        linarith only [mul_nonneg sp.le (non (left L w)),mul_nonneg pp.le (non (2*L)),
          mul_nonneg qp.le (non w)]
      exact lower L w
    have low : 0 ≤ rectSpectralCurve R L v-(2*a*L+rectAsympOffset R) := by
      have win := hv.2 w wdomain
      rw [identity,wz,peak] at win
      rw [delta]
      linarith only [win,wgood]
    obtain ⟨_,l₁,l₂,l₃,_,l₄⟩ := room L v lp lg (widths _ lp _ hv)
    have far (x : ℝ) (h : g*L-K ≤ x) : rem x ≤ rectAsympError R L :=
      (rt x).trans (Real.exp_le_exp.mpr (show -x ≤ K-g*L by linarith only [h]))
    have r : S*rem (right L v) ≤ gamma+S*rectAsympError R L := by
      unfold gamma
      split
      · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left
          (r1 _ (le_max_left _ _)) sp.le) (mul_nonneg sp.le (Real.exp_pos _).le)
      next gt =>
        rw [zero_add]
        exact mul_le_mul_of_nonneg_left (far _ (l₄ (lt_of_not_ge gt))) sp.le
    have u : T L v ≤ gamma+W*rectAsympError R L := by
      unfold T
      linarith only [r,congrArg (· * rectAsympError R L) law,mul_le_mul_of_nonneg_left (far _ l₁) sp.le,
        mul_le_mul_of_nonneg_left (far _ l₂) qp.le,mul_le_mul_of_nonneg_left (far _ l₃) pp.le]
    have exactCost : rectSpectralCurve R L v-(2*a*L+rectAsympOffset R) =
        W*J (Y L v) - W*best + T L v - gamma := by rw [identity,delta]; ring
    refine ⟨low,?_,?_⟩
    · linarith only [exactCost,u,mul_le_mul_of_nonneg_left (top (Y L v)) wp.le]
    change (θ (Y L v)-a)^2 ≤ _
    apply le_of_mul_le_mul_left _ wp
    linarith only [low,exactCost,u,mul_le_mul_of_nonneg_left (stable (Y L v)) wp.le]
  have existence : ∀ L : ℝ, 0 < L → ∃ w, IsCurveMaximizer R L w := by
    intro L lp
    have cont : Continuous (rectSpectralCurve R L) := by
      have cl : Continuous lens := by
        rw [show lens = fun z => log (exp z + 1) - z/2 - log 2 from funext formula]
        exact (((Real.continuous_exp.add continuous_const).log
          (fun x => (add_pos (Real.exp_pos x) zero_lt_one).ne')).sub (continuous_id'.div_const 2)).sub continuous_const
      unfold rectSpectralCurve wireCurve siteCap
      fun_prop
    obtain ⟨v,hv,top⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr (show (0:ℝ) ≤ 2*L by positivity)) cont.continuousOn
    exact ⟨v,hv,fun _ h => top h⟩
  refine ⟨existence,?_,?_⟩
  · intro L v lp hv
    exact ⟨widths L lp v hv,fun lg => quality L v lp lg hv⟩
  intro v good
  have gt : Tendsto (fun L : ℝ => g*L) atTop atTop := tendsto_id.const_mul_atTop speedp
  have ev : ∀ᶠ L : ℝ in atTop, 0 < L ∧ K ≤ g*L ∧ IsCurveMaximizer R L (v L) :=
    (eventually_gt_atTop 0).and ((gt.eventually (eventually_ge_atTop K)).and good)
  have lim : Tendsto (rectAsympError R) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_atTop_add_const_right atTop (-K) gt)
    exact h.congr' (Eventually.of_forall fun L => by
      change exp (-(g*L+ -K)) = exp (K-g*L)
      congr 1
      ring)
  constructor
  · have small : Tendsto (fun L => rectSpectralCurve R L (v L)-(2*a*L+rectAsympOffset R)) atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ (by simpa only [mul_zero] using lim.const_mul W :
        Tendsto (fun L => W*rectAsympError R L) atTop (𝓝 0))
      · filter_upwards [ev] with L h
        exact (quality _ _ h.1 h.2.1 h.2.2).1
      filter_upwards [ev] with L h
      exact (quality _ _ h.1 h.2.1 h.2.2).2.1
    have r := small.add_const (rectAsympOffset R)
    simp only [zero_add,← sub_sub,sub_add_cancel] at r
    exact r
  have small : Tendsto (fun L => (rectAsympRatio R L (v L)-a)^2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall (fun _ => sq_nonneg _)) ?_
      (by simpa only [mul_zero] using lim.const_mul 4 : Tendsto (fun L => 4*rectAsympError R L) atTop (𝓝 0))
    filter_upwards [ev] with L h
    exact (quality _ _ h.1 h.2.1 h.2.2).2.2
  have prob : Tendsto (fun L => rectAsympRatio R L (v L)) atTop (𝓝 a) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simpa only [Real.sqrt_sq_eq_abs,Real.sqrt_zero,Real.dist_eq] using small.sqrt
  have other : Tendsto (fun L => 1-rectAsympRatio R L (v L)) atTop (𝓝 b) := tendsto_const_nhds.sub prob
  have move := (((prob.div other bp.ne').log (div_pos ap bp).ne').const_mul (W/R))
  have e : a/b = q/S := by
    rw [← ar,← br]
    field_simp
  rw [e] at move
  refine move.congr' (Eventually.of_forall ?_)
  intro L
  change W/R*log (θ (Y L (v L))/(1-θ (Y L (v L)))) = v L-c*L
  rw [ct,show ∀ y, θ y / (1/(1+exp y)) = exp y by
    intro y
    unfold θ
    field_simp,Real.log_exp]
  unfold Y
  field_simp
  linarith only [congrArg (· * L) cr]

end Proof
