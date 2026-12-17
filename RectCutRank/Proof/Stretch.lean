import RectCutRank.Proof.Profiles
import RectCutRank.Proof.Localization
import RectCutRank.Proof.IntegerWinner

/-!
# A smaller sufficient cutoff

The coarse localization first uses the entropy bound to lower the total
slack to 40. Once both band differences reach 15 in magnitude, using
the sharper band estimates lowers it again to 14. Together with the bound on the
larger band this permits log d ≥ 50. The integer step uses sigmoid
estimates at distance 20, and the final comparison uses exp 24 ≥ 2^24.
-/

namespace Proof.Aspect

open Spec Real Set Filter Topology

def ShortCoarse (L : ℝ) (x y : CutProfile) :=
  x 4-y 4 ≤ -15 ∧ 15 ≤ x 5-y 5 ∧
  min (x 0-y 0) (x 3-y 3) ≤ -15 ∧ min (x 1-y 1) (x 2-y 2) ≤ -15 ∧
  deficit L x y/25 ≤ q*L-(plus x y-α*C (x-y))

theorem screenShort :
    (∀ x y : CutProfile, E_2 2 x y = value x y ∧ E_2 2 x y = E_2 2 y x) ∧
    (1/100000 < ideal-reserve ∧ ideal-reserve ≤ 1/3000) ∧
    ∀ L : ℝ, 50 ≤ L → ∀ x y : CutProfile, RectRealFaceRelaxation L x → RectRealFaceRelaxation L y →
      y 5 ≤ x 5 → q*L+reserve ≤ value x y → Fine L x y := by
  have lo : 618/1000 < α := by
    unfold α q
    linarith only [(Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 2236/1000)).mpr
      (by norm_num : (2236/1000:ℝ)^2 < 5)]
  have hi : α < 6181/10000 := by
    unfold α q
    linarith only [(Real.sqrt_lt (by norm_num : (0:ℝ) ≤ 5) (by norm_num : (0:ℝ) ≤ 22362/10000)).mpr
      (by norm_num)]
  have ap : 0 < α := by linarith only [lo]
  have qa : q = 2*α := by unfold α; ring
  have sa : s = 1-α := by unfold s α q; ring
  have pa : p = 2*α-1 := by unfold p α q; ring
  have sp : 0 < s := by linarith only [sa,hi]
  have pp : 0 < p := by linarith only [pa,lo]
  have qp : 0 < q := by linarith only [qa,lo]
  have mass : 4*s+p+q=3 := by linarith only [sa,pa,qa]
  have h1 : 2*s+p=1 := by linarith only [sa,pa]
  have h2 : 2*s+q=2 := by linarith only [sa,qa]
  have h3 : 2*s+2*p=q := by linarith only [sa,pa,qa]
  obtain ⟨rep,limit,_⟩ := localize
  have lg : log 2 ≤ 7/10 := by
    apply Real.log_le_iff_le_exp (by norm_num) |>.mpr
    have r := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/100+1) (Real.add_one_le_exp (1/100)) 70
    rw [← Real.exp_nat_mul] at r
    push_cast at r
    exact le_trans (by norm_num : (2:ℝ) ≤ (1/100+1)^70)
      (r.trans (Real.exp_le_exp.mpr (by norm_num)))
  have softbound (x : ℝ) : max 0 x ≤ softplus x ∧ softplus x ≤ max 0 x+7/10 := by
    have a := Real.log_nonneg (show 1 ≤ 1+exp x from le_add_of_nonneg_right (Real.exp_pos _).le)
    have b := Real.log_le_log (Real.exp_pos x) (show exp x ≤ 1+exp x from le_add_of_nonneg_left zero_le_one)
    rw [Real.log_exp] at b
    refine ⟨max_le a b,?_⟩
    have h : 1+exp x ≤ 2*exp (max 0 x) := by
      rw [two_mul]
      exact add_le_add (Real.one_le_exp_iff.mpr (le_max_left _ _))
        (Real.exp_le_exp.mpr (le_max_right _ _))
    have u := Real.log_le_log (by positivity) h
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_exp] at u
    unfold softplus
    linarith only [u,lg]
  let J := fun x : ℝ => α*x-softplus x
  let top := α*log α+s*log s
  have prob (x : ℝ) : 0 < sig x := by unfold sig; positivity
  have rest (x : ℝ) : 1-sig x = 1/(1+exp x) := by unfold sig; field_simp;ring
  have cp (x : ℝ) : 0 < 1-sig x := by rw [rest]; positivity
  have splitJ (x : ℝ) : J x = α*log (sig x)+s*log (1-sig x) := by
    rw [rest,Real.log_div one_ne_zero (by positivity),Real.log_one]
    unfold J sig softplus
    rw [Real.log_div (by positivity) (by positivity),Real.log_exp,sa]
    ring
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
  have stable (x : ℝ) : J x+(sig x-α)^2/4 ≤ top := by
    have a := rel _ _ (prob x) ap (by linarith only [cp x]) (by linarith only [hi])
    have b := rel _ _ (cp x) sp (by linarith only [prob x]) (by linarith only [sa,ap])
    rw [splitJ]
    unfold top
    linarith only [a,b,sa,sq_nonneg (1-sig x-s)]
  let tail := fun t : ℝ => log (1+exp (-|t|))
  let rem := fun t : ℝ => log 2-tail t
  have left (x : ℝ) (neg : x ≤ 0) : tail x = softplus x := by
    rw [show tail x = log (1+exp (-|x|)) from rfl,abs_of_nonpos neg,neg_neg]
    rfl
  have part (x : ℝ) : softplus x = max 0 x + tail x := by
    rcases le_total x 0 with n|n
    · rw [max_eq_left n,zero_add,left x n]
    have rep : 1+exp x = exp x*(1+exp (-x)) := by
      rw [Real.exp_neg]
      field_simp
      exact add_comm _ _
    unfold tail softplus
    rw [max_eq_right n,abs_of_nonneg n,rep,Real.log_mul (by positivity) (by positivity),Real.log_exp]
  have non (t : ℝ) : 0 ≤ rem t := sub_nonneg.mpr (Real.log_le_log (by positivity)
    (show 1+exp (-|t|) ≤ 2 by linarith only [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg t))]))
  have loss (x : ℝ) (neg : x ≤ -1/100) : 1/202 ≤ rem x := by
    have p : exp x ≤ 100/101 := by
      have g := Real.add_one_le_exp (-x)
      rw [Real.exp_neg,← one_div] at g
      rw [le_div_iff₀ (by norm_num)]
      linarith only [(le_div_iff₀ (Real.exp_pos _)).mp g, mul_le_mul_of_nonneg_right neg (Real.exp_pos x).le]
    have z := Real.log_le_sub_one_of_pos (show 0 < (1+exp x)/2 by positivity)
    rw [Real.log_div (by positivity) (by norm_num)] at z
    unfold rem
    rw [left x (by linarith only [neg]),softplus]
    linarith only [z,p]
  let ε : ℝ := 1/1000000
  have tiny (x : ℝ) (h : 15 ≤ |x|) : tail x ≤ ε := by
    have p : 1000000 ≤ exp |x| := by
      have q := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/10+1) (Real.add_one_le_exp (1/10)) 150
      rw [← Real.exp_nat_mul] at q
      push_cast at q
      exact le_trans (by norm_num : (1000000:ℝ) ≤ (1/10+1)^150)
        (q.trans (Real.exp_le_exp.mpr (by linarith only [h])))
    have u := Real.log_le_sub_one_of_pos (show 0 < 1+exp (-|x|) by positivity)
    unfold tail
    refine u.trans ?_
    rw [add_sub_cancel_left,Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) p
  have pair (x y : ℝ) (h : min x y ≤ -15) :
      tail x + tail y ≤ log 2-rem (max x y)+ε := by
    unfold rem
    rw [sub_sub_cancel]
    rcases le_total x y with p|p
    · rw [min_eq_left p] at h
      rw [max_eq_right p,add_comm (tail x)]
      exact add_le_add_right (tiny x (by linarith only [h,neg_le_abs x])) _
    rw [min_eq_right p] at h
    rw [max_eq_left p]
    exact add_le_add_right (tiny y (by linarith only [h,neg_le_abs y])) _
  have equal (x y : CutProfile) :
      value x y = (plus x y-α*C (x-y)) + C (fun i => tail (x i-y i)) + 3*J (tilt x y) := by
    unfold value plus J
    have e : C (fun i => softplus (x i-y i)) =
        C (fun i => max 0 (x i-y i))+C (fun i => tail (x i-y i)) := by
      simp only [C,total,part]
      ring
    rw [e]
    unfold tilt
    ring
  have reserveBound : -21/10 ≤ reserve := by
    have h := Real.log_pos (by norm_num : (1:ℝ) < 2)
    have e := (softbound (2*log 2/3)).2
    rw [max_eq_right (by positivity)] at e
    unfold reserve
    linarith only [e]
  have coarse : ∀ L : ℝ, 50 ≤ L → ∀ x y : CutProfile, RectRealFaceRelaxation L x → RectRealFaceRelaxation L y →
      y 5 ≤ x 5 → q*L+reserve ≤ value x y → ShortCoarse L x y := by
    intro L big x y ax ay ord win
    have pay : q*L-21/10 ≤ value x y := by linarith only [win,reserveBound]
    have lp : 0 < L := by linarith only [big]
    have bounds (x : CutProfile) (h : RectRealFaceRelaxation L x) :
        0 ≤ x 4 ∧ 0 ≤ x 5 ∧ 2*x 4 ≤ total x ∧ 2*x 5 ≤ total x ∧
        0 ≤ total x ∧ total x ≤ 4*L ∧ x 4 ≤ 2*L := by
      obtain ⟨⟨a,b,c,e⟩,u,w,v,z⟩ := h
      have t : total x ≤ 4*L := by unfold total; linarith only [a.2,b.2,c.2,e.2]
      have k : 2*x 4 ≤ total x := by unfold total; linarith only [u.2,w.2]
      refine ⟨(abs_nonneg _).trans u.1,(abs_nonneg _).trans v.1,k,?_,?_,t,by linarith only [t,k]⟩
      · unfold total
        linarith only [v.2,z.2]
      unfold total
      linarith only [a.1,b.1,c.1,e.1]
    obtain ⟨xu,xv,gu,gv,xn,_,_⟩ := bounds x ax
    obtain ⟨yu,yv,_,_,_,cy,cu⟩ := bounds y ay
    obtain ⟨⟨a,b,c,e⟩,f,j,g,h⟩ := ax
    obtain ⟨⟨A,B,D,E⟩,_,_,G,H⟩ := ay
    let X := total x
    let Y := 4*L-total y
    let z := fun i : Fin 6 => max 0 (x i-y i)
    let w := fun i : Fin 6 => max 0 (y i-x i)
    let Z := total z
    let P := plus x y
    let N := plus y x
    have y0 : 0 ≤ Y := sub_nonneg.mpr cy
    have eq : P-N = C (x-y) := by
      have t (a b : ℝ) : max 0 (a-b)-max 0 (b-a) = a-b := by
        rcases le_total a b with le|le
        · rw [max_eq_left (sub_nonpos.mpr le),max_eq_right (sub_nonneg.mpr le)]
          ring
        rw [max_eq_left (sub_nonpos.mpr le),max_eq_right (sub_nonneg.mpr le)]
        ring
      simp only [P,N,plus,C,total,Pi.sub_apply]
      linarith only [congrArg (s * ·) (t (x 0) (y 0)),congrArg (s * ·) (t (x 1) (y 1)),
        congrArg (s * ·) (t (x 2) (y 2)),congrArg (s * ·) (t (x 3) (y 3)),
        congrArg (p * ·) (t (x 4) (y 4)),congrArg (q * ·) (t (x 5) (y 5))]
    have main : C (fun i => softplus (x i-y i)) ≤ P+21/10 := by
      have step (i) := (softbound (x i-y i)).2
      unfold P plus C total
      linarith only [mass,mul_le_mul_of_nonneg_left (step 0) sp.le,mul_le_mul_of_nonneg_left (step 1) sp.le,
        mul_le_mul_of_nonneg_left (step 2) sp.le,mul_le_mul_of_nonneg_left (step 3) sp.le,
        mul_le_mul_of_nonneg_left (step 4) pp.le,mul_le_mul_of_nonneg_left (step 5) qp.le]
    have mh := max_le_iff.mp (softbound (tilt x y)).1
    unfold tilt at mh
    unfold value tilt at pay
    have P0 : q*L-21/5 ≤ P := by linarith only [main,pay,mh.1]
    have N0 : q*L-21/5 ≤ N := by linarith only [main,pay,mh.2,eq]
    have zle (i) (p : 0 ≤ x i) (q : 0 ≤ y i) : z i ≤ x i :=
      max_le p (sub_le_self _ q)
    have zl : Z ≤ X := add_le_add (add_le_add (add_le_add
      (zle 0 a.1 A.1) (zle 1 b.1 B.1)) (zle 2 c.1 D.1)) (zle 3 e.1 E.1)
    have P1 : P ≤ 9/8*X := by
      change s*Z+p*z 4+q*z 5 ≤ _
      have bound : s + p/2 + q/2 ≤ 9/8 := by linarith only [sa,pa,qa,hi]
      linarith only [mul_le_mul_of_nonneg_left zl sp.le,
        mul_le_mul_of_nonneg_left (zle 4 xu yu) pp.le,mul_le_mul_of_nonneg_left (zle 5 xv yv) qp.le,
        mul_le_mul_of_nonneg_left gu pp.le,mul_le_mul_of_nonneg_left gv qp.le,
        mul_le_mul_of_nonneg_right bound xn]
    have base : 1235/1000*L ≤ q*L := mul_le_mul_of_nonneg_right (by linarith only [lo,qa]) lp.le
    have XL : L < X := by linarith only [P0,P1,base,big]
    have cap (i : Fin 6) (l : x i ≤ L) (r : y i ≤ L) : w i ≤ L-x i :=
      max_le (sub_nonneg.mpr l) (sub_le_sub_right r _)
    have wa := cap 0 a.2 A.2
    have wb := cap 1 b.2 B.2
    have wc := cap 2 c.2 D.2
    have we := cap 3 e.2 E.2
    have W : total w ≤ 4*L-X := by
      unfold X total
      linarith only [wa,wb,wc,we]
    have neg : x 4 ≤ y 4 := by
      by_contra! r
      have short : N ≤ s*(4*L-X) := by
        change s*total w+p*max 0 (y 4-x 4)+q*max 0 (y 5-x 5) ≤ _
        rw [max_eq_left (sub_nonpos.mpr r.le),max_eq_left (sub_nonpos.mpr ord),mul_zero,add_zero,
          mul_zero,add_zero]
        exact mul_le_mul_of_nonneg_left W sp.le
      have g := mul_le_mul_of_nonneg_right (show s ≤ 382/1000 by linarith only [sa,lo]) lp.le
      linarith only [N0,base,big,short,mul_lt_mul_of_pos_left XL sp,g]
    have N1 : N ≤ s*total w+p*(2*L-x 4) := by
      change s*total w+p*max 0 (y 4-x 4)+q*max 0 (y 5-x 5) ≤ _
      rw [max_eq_right (sub_nonneg.mpr neg),max_eq_left (sub_nonpos.mpr ord),mul_zero,add_zero]
      exact add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_right cu _) pp.le) _
    have Xcap : X ≤ 2*L+12 := by
      by_contra! contra
      linarith only [N1,N0,mul_le_mul_of_nonneg_left W sp.le,congrArg (· * L) h3,
        mul_lt_mul_of_pos_left contra sp,mul_nonneg pp.le xu,sa,hi]
    have split (i j k l : Fin 6) (wi : w i ≤ L-x i) (wj : w j ≤ L-x j)
        (xi : 0 ≤ x i) (xj : 0 ≤ x j) (k0 : x k ≤ x i+x 4) (l0 : x l ≤ x j+x 4)
        (xs : X = x i+x j+x k+x l) (ws : total w = w i+w j+w k+w l) :
        x k ≤ y k ∨ x l ≤ y l := by
      by_contra! more
      have u : w k = 0 := max_eq_left (sub_nonpos.mpr more.1.le)
      have r : w l = 0 := max_eq_left (sub_nonpos.mpr more.2.le)
      have sm : total w ≤ 2*L-(x i+x j) := by linarith only [wi,wj,u,r,ws]
      have z : p*x 4 + s*(x i+x j) ≤ 21/5 := by
        linarith only [N1,N0,mul_le_mul_of_nonneg_left sm sp.le,congrArg (· * L) h3]
      have f := mul_le_mul_of_nonneg_right (show 1/5 ≤ p by linarith only [pa,lo]) xu
      have g := mul_le_mul_of_nonneg_right (show 1/5 ≤ s by linarith only [sa,hi]) (add_nonneg xi xj)
      linarith only [f,g,XL,big,k0,l0,xs,z]
    have cut (i j : Fin 6) (yi : y i ≤ L) (yj : y j ≤ L) (xi : x i ≤ L) (xj : x j ≤ L)
        (f : Face (y i) (y j) (y 5)) (e : x i ≤ y i ∨ x j ≤ y j) :
        2*(z i+z j) ≤ (L-y i)+(L-y j)+y 5 := by
      obtain ⟨l,r⟩ := abs_le.mp f.1
      rcases e with h|h
      · have p : z i = 0 := max_eq_left (sub_nonpos.mpr h)
        have n : z j ≤ L-y j := max_le (sub_nonneg.mpr yj) (sub_le_sub_right xj _)
        linarith only [p,n,r]
      have p : z j = 0 := max_eq_left (sub_nonpos.mpr h)
      have n : z i ≤ L-y i := max_le (sub_nonneg.mpr yi) (sub_le_sub_right xi _)
      linarith only [p,n,l]
    obtain ⟨fi,fj⟩ := abs_le.mp f.1
    obtain ⟨ji,jj⟩ := abs_le.mp j.1
    have zfirst := cut 1 2 B.2 D.2 b.2 c.2 G (split 0 3 1 2 wa we a.1 e.1
      (by linarith only [fi]) (by linarith only [jj]) (by unfold X total;ring) (by unfold total;ring))
    have zlast := cut 3 0 E.2 A.2 e.2 a.2 H (split 2 1 3 0 wc wb c.1 b.1
      (by linarith only [ji]) (by linarith only [fj]) (by unfold X total;ring) (by unfold total;ring))
    have small : Z ≤ Y/2+y 5 := by
      unfold Z Y total
      linarith only [zfirst,zlast]
    have form : P = q*(x 5-y 5)+s*Z := by
      change s*Z+p*max 0 (x 4-y 4)+q*max 0 (x 5-y 5) = _
      rw [max_eq_left (sub_nonpos.mpr neg),max_eq_right (sub_nonneg.mpr ord),mul_zero,add_zero,add_comm]
    let V := X-2*x 5
    let U := x 4+(2*L-y 4)
    have vp : 0 ≤ V := sub_nonneg.mpr gv
    have up : 0 ≤ U := add_nonneg xu (sub_nonneg.mpr cu)
    have dec : q*L-(P-α*C (x-y)) = α*(p*U+s*V+s*Y+2*s*y 5)-s*Z := by
      have dif : C (x-y) = s*(X-(4*L-Y))+p*(x 4-y 4)+q*(x 5-y 5) := by
        simp only [C,X,Y,total,Pi.sub_apply]
        ring
      have bal : q-α*q=2*α*s := by linarith only [congrArg (α * ·) h2,qa]
      rw [form,dif]
      unfold U V
      linarith only [congrArg (· * (x 5-y 5)) bal,congrArg (· * (2*α*L)) h1,congrArg (· * L) qa]
    have support : (U+V+Y+y 5)/25 ≤ q*L-(P-α*C (x-y)) := by
      have a0 : α*p ≥ 1/25 := by
        linarith only [mul_le_mul lo.le (show 23/100 ≤ p by linarith only [pa,lo])
          (by norm_num) ap.le]
      have b0 : (α-1/2)*s ≥ 1/25 := by
        linarith only [mul_le_mul (show 11/100 ≤ α-1/2 by linarith only [lo])
          (show 38/100 ≤ s by linarith only [sa,hi]) (by norm_num) (show 0 ≤ α-1/2 by linarith only [lo])]
      have e1 : α*s ≥ 1/25 := by linarith only [b0,sp]
      have e2 : 2*α*s-s ≥ 1/25 := by linarith only [b0]
      rw [dec]
      linarith only [mul_le_mul_of_nonneg_left small sp.le,mul_le_mul_of_nonneg_right a0 up,
        mul_le_mul_of_nonneg_right b0 y0,mul_le_mul_of_nonneg_right e1 vp,mul_le_mul_of_nonneg_right e2 yv]
    have sum : U+V+Y+y 5 ≤ 40 := by
      have cap : C (fun i => tail (x i-y i)) ≤ 3*log 2 := by
        have n (i) := non (x i-y i)
        unfold C total
        unfold rem at n
        linarith only [mul_le_mul_of_nonneg_left (n 0) sp.le,mul_le_mul_of_nonneg_left (n 1) sp.le,
          mul_le_mul_of_nonneg_left (n 2) sp.le,mul_le_mul_of_nonneg_left (n 3) sp.le,
          mul_le_mul_of_nonneg_left (n 4) pp.le,mul_le_mul_of_nonneg_left (n 5) qp.le,
          congrArg (· * log 2) mass]
      have price : (3-2*s)*log 2 ≤ 159/100 := by
        linarith only [mul_le_mul_of_nonneg_left lg (show 0 ≤ 3-2*s by linarith only [sa,lo]),sa,hi]
      rw [equal] at win
      have v : ideal=3*top+2*s*log 2 := rfl
      unfold P at support
      linarith only [win,support,cap,price,v,limit.2,stable (tilt x y),sq_nonneg (sig (tilt x y)-α)]
    have neg4 : x 4-y 4 ≤ -15 := by
      change x 4+(2*L-y 4)+V+Y+y 5 ≤ 40 at sum
      linarith only [sum,big,vp,y0,yv]
    have pos5 : 15 ≤ x 5-y 5 := by
      have cap : Z ≤ 40 := by linarith only [sum,up,vp,y0,small]
      by_contra! no
      linarith only [P0,base,big,form,mul_le_mul_of_nonneg_left no.le qp.le,
        mul_le_mul_of_nonneg_left cap sp.le,qa,sa,hi,lo]
    -- With both bands separated, only the four site tails can still cost log 2.
    have sharper : U+V+Y+y 5 ≤ 14 := by
      have cap : C (fun i => tail (x i-y i)) ≤ 4*s*log 2+3*ε := by
        have n (i) := non (x i-y i)
        have i := tiny (x 4-y 4) (by linarith only [neg4,neg_le_abs (x 4-y 4)])
        have j := tiny (x 5-y 5) (pos5.trans (le_abs_self _))
        unfold C total
        unfold rem at n
        linarith only [mul_le_mul_of_nonneg_left (n 0) sp.le,mul_le_mul_of_nonneg_left (n 1) sp.le,
          mul_le_mul_of_nonneg_left (n 2) sp.le,mul_le_mul_of_nonneg_left (n 3) sp.le,
          mul_le_mul_of_nonneg_left i pp.le, mul_le_mul_of_nonneg_left j qp.le,
          congrArg (· * ε) mass,mul_nonneg sp.le (show 0 ≤ ε by unfold ε; norm_num)]
      have price : 2*s*log 2 ≤ 54/100 := by
        linarith only [mul_le_mul_of_nonneg_left lg sp.le,sa,lo]
      rw [equal] at win
      have v : ideal=3*top+2*s*log 2 := rfl
      unfold P at support
      unfold ε at cap
      linarith only [win,support,cap,price,v,limit.2,stable (tilt x y),sq_nonneg (sig (tilt x y)-α)]
    have s0 : x 5 ≤ L+6 := by linarith only [Xcap,show 2*x 5 ≤ X from gv]
    have yr (i j : Fin 6) (g : y i ≤ L) (h : y j ≤ L) : y i+y j ≤ 2*L :=
      by linarith only [g,h]
    have t0 : X-total y ≤ 2*x 5-4*L+14 := by
      have s1 : V+Y ≤ 14 := by linarith only [sharper,up,yv]
      unfold Y V at s1
      linarith only [s1]
    have pair (u v r w : ℝ) (t : u+v+r+w ≤ 2*x 5-4*L+14) (l : -2*L+x 5 ≤ r+w) : min u v ≤ -15 := by
      by_contra! no
      linarith only [t,l,(lt_min_iff.mp no).1,(lt_min_iff.mp no).2,big,s0]
    refine ⟨neg4,pos5,?_,?_,?_⟩
    · apply pair _ _ (x 1-y 1) (x 2-y 2)
      · unfold X total at t0
        linarith only [t0]
      linarith only [g.2,yr _ _ B.2 D.2]
    · apply pair _ _ (x 0-y 0) (x 3-y 3)
      · unfold X total at t0
        linarith only [t0]
      linarith only [h.2,yr _ _ A.2 E.2]
    change (x 4+y 5+Y)/25 ≤ q*L-(P-α*C (x-y))
    unfold U at support
    linarith only [support,vp,cu]
  refine ⟨rep,limit,?_⟩
  intro L big x y hx hy ord win
  have coarse := coarse L big x y hx hy ord win
  obtain ⟨i,j,k,l,m⟩ := coarse
  let A := max (x 0-y 0) (x 3-y 3)
  let B := max (x 1-y 1) (x 2-y 2)
  have ep : 0 ≤ ε := by unfold ε;norm_num
  have cap : C (fun i => tail (x i-y i)) ≤ 2*s*log 2-s*rem A-s*rem B+3*ε := by
    have a := pair _ _ k
    have b := pair _ _ l
    have c := tiny (x 4-y 4) (by linarith only [i,neg_le_abs (x 4-y 4)])
    have d := tiny (x 5-y 5) (j.trans (le_abs_self _))
    unfold C total A B
    linarith only [mul_le_mul_of_nonneg_left a sp.le,mul_le_mul_of_nonneg_left b sp.le,
      mul_le_mul_of_nonneg_left c pp.le,mul_le_mul_of_nonneg_left d qp.le,congrArg (· * ε) mass,
      mul_nonneg sp.le ep]
  have xp : 0 ≤ x 4 := (abs_nonneg _).trans hx.2.1.1
  have yp : 0 ≤ y 5 := (abs_nonneg _).trans hy.2.2.2.1.1
  have dp : 0 ≤ deficit L x y := by
    obtain ⟨a,b,c,e⟩ := hy.1
    unfold deficit total
    linarith only [a.2,b.2,c.2,e.2,xp,yp]
  let z := sig (tilt x y)
  have gap : deficit L x y/25+s*rem A+s*rem B+3*(z-α)^2/4 ≤ 1/2500 := by
    rw [equal] at win
    have v : ideal=3*top+2*s*log 2 := rfl
    have err : 1/3000+3*ε ≤ 1/2500 := by unfold ε;norm_num
    unfold z
    apply le_trans _ err
    linear_combination m + win + cap + 3 * stable (tilt x y) + limit.2 - v
  have a := mul_nonneg sp.le (non A)
  have b := mul_nonneg sp.le (non B)
  have sq := sq_nonneg (z-α)
  have close : 59/100 < z ∧ z < 65/100 := by
    have est : (z-α)^2 < (1/40:ℝ)^2 := by linarith only [gap,dp,a,b]
    have r := (sq_lt_sq₀ (abs_nonneg (z-α)) (show (0:ℝ) ≤ 1/40 by norm_num)).mp
      (by rw [sq_abs];exact est)
    obtain ⟨r1,r2⟩ := abs_lt.mp r
    exact ⟨by linarith only [r1,lo],by linarith only [r2,hi]⟩
  have small (x : ℝ) (h : s*rem x ≤ 1/2500) : -1/100 ≤ x := by
    by_contra! less
    linarith only [h,mul_le_mul_of_nonneg_left (loss x less.le) sp.le,sa,hi]
  refine ⟨by linarith only [gap,a,b,sq],small A (by linarith only [gap,dp,b,sq]),
    small B (by linarith only [gap,dp,a,sq]),?_,?_⟩
  · have h := (lt_div_iff₀ (show 0 < 1+exp (tilt x y) by positivity)).mp close.1
    linarith only [h]
  have h := (div_lt_iff₀ (show 0 < 1+exp (tilt x y) by positivity)).mp close.2
  linarith only [h]

end Proof.Aspect

namespace Proof.Aspect

open Spec Real Set Filter Topology

theorem pinShort :
    (∀ d : ℕ, ∀ v : Shape, Fits d v → RectRealFaceRelaxation (log d) (logs v) ∧ Rigid (logs v)) ∧
    (∀ d : ℕ, 2 ≤ d → Fits d (d,d,2,2,1,d*2) ∧ Fits d (d,d,d,d,d*d,1) ∧
      Winner (log d) (logs (d,d,2,2,1,d*2)) (logs (d,d,d,d,d*d,1))) ∧
    (∀ L : ℝ, 0 ≤ L → 0 ≤ optimum L-(q*L+reserve) ∧
        optimum L-(q*L+reserve) ≤ 6*exp (-L)) ∧
    Tendsto (fun L => optimum L-q*L) atTop (𝓝 reserve) ∧
    (∀ L : ℝ, 50 ≤ L → ∃ c ∈ Icc 0 L, q*L+ideal ≤ chart L c L L) ∧
    (∀ L : ℝ, ∀ x y, Winner L x y → value x y = optimum L) ∧
    (∀ L : ℝ, 50 ≤ L → ∀ x y : CutProfile, RectRealFaceRelaxation L x → RectRealFaceRelaxation L y →
      Rigid x → Rigid y → Fine L x y →
      value x y ≤ optimum L ∧ (value x y = optimum L ↔ Winner L x y)) := by
  obtain ⟨transfer,labels,near,converge,_,winner,_⟩ := pin
  have lo : 618/1000 < α := by
    unfold α q
    linarith only [(Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 2236/1000)).mpr
      (by norm_num : (2236/1000:ℝ)^2 < 5)]
  have hi : α < 6181/10000 := by
    unfold α q
    linarith only [(Real.sqrt_lt (by norm_num : (0:ℝ) ≤ 5) (by norm_num : (0:ℝ) ≤ 22362/10000)).mpr
      (by norm_num)]
  have ap : 0 < α := by linarith only [lo]
  have qa : q = 2*α := by unfold α; ring
  have sa : s = 1-α := by unfold s α q; ring
  have pa : p = 2*α-1 := by unfold p α q; ring
  have sp : 0 < s := by linarith only [sa,hi]
  have pp : 0 < p := by linarith only [pa,lo]
  have qp : 0 < q := by linarith only [qa,lo]
  have mass : 4*s+p+q=3 := by linarith only [sa,pa,qa]
  have h1 : 2*s+p=1 := by linarith only [sa,pa]
  have h2 : 2*s+q=2 := by linarith only [sa,qa]
  have h3 : 2*s+2*p=q := by linarith only [sa,pa,qa]
  let t₀ := 2*log 2/3
  have origin : 6134/10000 ≤ sig t₀ ∧ sig t₀ ≤ 6136/10000 := by
    have cube : (exp t₀)^3 = 4 := by
      rw [← Real.exp_nat_mul]
      push_cast
      rw [show 3*t₀=log 2+log 2 by unfold t₀;ring,Real.exp_add,Real.exp_log (by norm_num)]
      norm_num
    have p := Real.exp_pos t₀
    have v : 15873/10000 ≤ exp t₀ := by
      apply (pow_le_pow_iff_left₀ (by norm_num) p.le (by decide : (3:ℕ) ≠ 0)).mp
      rw [cube]
      norm_num
    have w : exp t₀ ≤ 15875/10000 := by
      apply (pow_le_pow_iff_left₀ p.le (by norm_num) (by decide : (3:ℕ) ≠ 0)).mp
      rw [cube]
      norm_num
    unfold sig
    exact ⟨(le_div_iff₀ (by positivity)).mpr (by linarith only [v]),
      (div_le_iff₀ (by positivity)).mpr (by linarith only [w])⟩
  have inc {x y : ℝ} (h : x ≤ y) : sig x ≤ sig y := by
    unfold sig
    field_simp
    linarith only [Real.exp_le_exp.mpr h]
  have tangent (x y : ℝ) : sig x*(y-x) ≤ softplus y-softplus x := by
    have der (v : ℝ) : HasDerivAt softplus (sig v) v :=
      ((Real.hasDerivAt_exp v).const_add 1).log (by positivity)
    have step (a b : ℝ) (lt : a < b) :
        sig a*(b-a) ≤ softplus b-softplus a ∧ softplus b-softplus a ≤ sig b*(b-a) := by
      have c := continuous_iff_continuousAt.mpr fun z => (der z).continuousAt
      obtain ⟨z,hz,eq⟩ := exists_hasDerivAt_eq_slope softplus sig lt c.continuousOn (fun v _ => der v)
      rw [eq_div_iff (sub_ne_zero.mpr lt.ne')] at eq
      rw [← eq]
      exact ⟨mul_le_mul_of_nonneg_right (inc hz.1.le) (sub_nonneg.mpr lt.le),
        mul_le_mul_of_nonneg_right (inc hz.2.le) (sub_nonneg.mpr lt.le)⟩
    rcases lt_trichotomy x y with h|h|h
    · exact (step _ _ h).1
    · rw [h,sub_self,sub_self,mul_zero]
    linarith only [(step _ _ h).2]
  have reflection (y : ℝ) : sig (-y) = 1-sig y := by
    unfold sig
    rw [Real.exp_neg]
    field_simp
    ring
  have nearlo (x : ℝ) (h : -1/50 ≤ x) : 45/100 ≤ sig x := by
    unfold sig
    rw [le_div_iff₀ (by positivity)]
    linarith only [Real.add_one_le_exp x,h]
  have nearhi (x : ℝ) (h : x ≤ 1/50) : sig x ≤ 55/100 := by
    have g := nearlo (-x) (by linarith only [h])
    rw [reflection] at g
    linarith only [g]
  have farlo (x : ℝ) (h : 20 ≤ x) : 95/100 ≤ sig x := by
    unfold sig
    rw [le_div_iff₀ (by positivity)]
    linarith only [Real.add_one_le_exp x,h]
  have farhi (x : ℝ) (h : x ≤ -20) : sig x ≤ 5/100 := by
    have g := farlo (-x) (by linarith only [h])
    rw [reflection] at g
    linarith only [g]
  have log2p := Real.log_pos (show (1:ℝ)<2 by norm_num)
  have log2l : log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have strict (L a b e : ℝ) (big : 50 ≤ L)
      (a0 : L-1/50 ≤ a) (a1 : a ≤ L) (b0 : L-1/100 ≤ b) (b1 : b ≤ L)
      (e0 : L-1/100 ≤ e) (e1 : e ≤ L) :
      ((L-a)+(L-b)+(L-e))/10 ≤ optimum L-chart a (log 2) b e := by
    let c := log 2
    have coeffA : 1/10 ≤ s*(sig (a-b)+sig (a-e))+q*sig (a+c)-2*sig t₀ := by
      have u := nearlo (a-b) (by linarith only [a0,b1])
      have v := nearlo (a-e) (by linarith only [a0,e1])
      have w := farlo (a+c) (by change 20 ≤ a+log 2;linarith only [a0,big,log2p])
      linarith only [mul_le_mul_of_nonneg_left (add_le_add u v) sp.le,sa,qa,lo,hi,
        mul_le_mul_of_nonneg_left w qp.le,origin.2]
    have coeffB (x : ℝ) (h : L-1/100 ≤ x) :
        1/10 ≤ sig t₀ -s*(sig (a-x)+sig (c-x))-p*sig (-(b+e)) := by
      have u := nearhi (a-x) (by linarith only [h,a1])
      have v := farhi (c-x) (by change log 2-x ≤ -20;linarith only [h,big,log2l])
      have w := farhi (-(b+e)) (by linarith only [big,b0,e0])
      linarith only [mul_le_mul_of_nonneg_left (add_le_add u v) sp.le,sa,pa,lo,hi,
        mul_le_mul_of_nonneg_left w pp.le,origin.1]
    have da := mul_le_mul_of_nonneg_right coeffA (sub_nonneg.mpr a1)
    have db := mul_le_mul_of_nonneg_right (coeffB b b0) (sub_nonneg.mpr b1)
    have de := mul_le_mul_of_nonneg_right (coeffB e e0) (sub_nonneg.mpr e1)
    have g : t₀ = (2*(L+c)-(L+L))/3 := by unfold t₀ c; ring
    have step := tangent t₀ ((2*(a+c)-(b+e))/3)
    have tangentA := add_le_add (add_le_add (tangent (a-b) (L-L)) (tangent (a-e) (L-L)))
      (add_le_add (tangent (c-e) (c-L)) (tangent (c-b) (c-L)))
    change _ ≤ chart L c L L-chart a c b e
    unfold chart
    rw [← g]
    linarith only [da,db,de,step,mul_le_mul_of_nonneg_left tangentA sp.le,
      mul_le_mul_of_nonneg_left (tangent (a+c) (L+c)) qp.le,
      mul_le_mul_of_nonneg_left (tangent (-(b+e)) (-(L+L))) pp.le,
      congrArg (sig t₀ * ·) g]
  have one (x : ℝ) (ix : ∃ n : ℕ, exp x = n) (h : x ≤ 1/100) : x=0 := by
    obtain ⟨n,en⟩ := ix
    have ep : 0 < (n:ℝ) := en ▸ Real.exp_pos x
    have low := Real.add_one_le_exp (-x)
    rw [Real.exp_neg,← one_div,en,le_div_iff₀ ep] at low
    have upper : (n:ℝ) < 2 := by
      linarith only [low,mul_le_mul_of_nonneg_right h ep.le]
    have np : 0 < n := Nat.cast_pos.mp ep
    have nt : n < 2 := by exact_mod_cast upper
    exact Real.exp_injective (by rw [en,show n=1 by omega,Nat.cast_one,Real.exp_zero])
  have two (c T : ℝ) (ic : ∃ n : ℕ, exp c = n)
      (lo : 7/5 < exp T) (hi : exp T < 2) (l : -1/20 ≤ 2*c-3*T) (r : 2*c-3*T ≤ 1/20) :
      c = log 2 := by
    have a : 19/20 ≤ exp (2*c-3*T) :=
      le_trans (by linarith only [l]) (Real.add_one_le_exp _)
    have b : exp (2*c-3*T) ≤ 20/19 := by
      have p := Real.add_one_le_exp (-(2*c-3*T))
      rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)] at p
      linarith only [p,mul_le_mul_of_nonneg_right r (Real.exp_pos (2*c-3*T)).le]
    obtain ⟨n,h⟩ := ic
    have sq : (n:ℝ)^2 = exp (2*c-3*T)*(exp T)^3 := by
      rw [← h,← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add]
      push_cast
      congr 1
      ring
    have low : (1:ℝ)^2 < (n:ℝ)^2 := by
      rw [sq]
      exact lt_of_lt_of_le (by norm_num : (1:ℝ)^2 < 19/20*(7/5)^3)
        (mul_le_mul a (pow_le_pow_left₀ (by norm_num) lo.le 3) (by positivity) (Real.exp_pos _).le)
    have high : (n:ℝ)^2 < (3:ℝ)^2 := by
      rw [sq]
      exact lt_of_le_of_lt (mul_le_mul b
        (pow_le_pow_left₀ (Real.exp_pos _).le hi.le 3) (by positivity) (by norm_num))
        (by norm_num)
    have j : 1 < n^2 := by rw [one_pow] at low; exact_mod_cast low
    have k : n^2 < 3^2 := by exact_mod_cast high
    have n1 : 1 < n := by nlinarith only [j]
    have n2 : n < 3 := by nlinarith only [k]
    rw [← Real.log_exp c,h,show n=2 by omega,Nat.cast_ofNat]
  have turn (a c b e : ℝ) :
      tilt (row a c) (other b e) = (2*(a+c)-(b+e))/3 ∧
      value (row a c) (other b e) = chart a c b e := by
    have price : tilt (row a c) (other b e) = (2*(a+c)-(b+e))/3 := by
      change (s*(a-b+(a-e)+(c-e)+(c-b))+p*(0-(b+e))+q*(a+c-0))/3 = _
      linarith only [congrArg (· * (a+c)) h2,congrArg (· * (b+e)) h1]
    refine ⟨price,?_⟩
    rw [value,price]
    change s*(softplus (a-b)+softplus (a-e)+softplus (c-e)+softplus (c-b))+
      p*softplus (0-(b+e))+q*softplus (a+c-0)-3*softplus _ = _
    rw [zero_sub,sub_zero]
    rfl
  have sym (a c b e : ℝ) : chart c a b e = chart a c b e := by
    unfold chart
    rw [add_comm c a]
    ring
  have tiny (x : ℝ) : 0 ≤ softplus x ∧ softplus x ≤ exp x := by
    unfold softplus
    exact ⟨Real.log_nonneg (le_add_of_nonneg_right (Real.exp_pos _).le),
      (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (add_sub_cancel_left _ _)⟩
  have fix (x : ℝ) : softplus x = x+softplus (-x) := by
    have eq : 1+exp x = exp x*(1+exp (-x)) := by
      rw [Real.exp_neg]
      field_simp
      exact add_comm _ _
    unfold softplus
    rw [eq,Real.log_mul (by positivity) (by positivity),Real.log_exp]
  have pin (L : ℝ) (big : 50 ≤ L) (x y : CutProfile)
      (hx : RectRealFaceRelaxation L x) (hy : RectRealFaceRelaxation L y) (ix : Rigid x) (iy : Rigid y) (h : Fine L x y) :
      value x y ≤ optimum L ∧ (value x y = optimum L → Winner L x y) := by
    obtain ⟨small,tight,_,loT,hiT⟩ := h
    have xu : 0 ≤ x 4 := (abs_nonneg _).trans hx.2.1.1
    have yv : 0 ≤ y 5 := (abs_nonneg _).trans hy.2.2.2.1.1
    obtain ⟨ha,hb,hc,he⟩ := hx.1
    obtain ⟨ya,yb,yc,ye⟩ := hy.1
    unfold deficit total at small
    have u := one _ (ix.1 4) (by linarith only [small,yv,ya.2,yb.2,yc.2,ye.2])
    have v := one _ (iy.1 5) (by linarith only [small,xu,ya.2,yb.2,yc.2,ye.2])
    obtain ⟨xy,zw,p⟩ := ix.2.1 u
    obtain ⟨be,ec,r⟩ := iy.2.2 v
    let b := y 0
    let e := y 1
    let a := max (x 0) (x 2)
    let c := min (x 0) (x 2)
    have b0 : L-1/100 ≤ b := by unfold b; linarith only [small,xu,yv,yb.2,yc.2,ye.2]
    have e0 : L-1/100 ≤ e := by unfold e; linarith only [small,xu,yv,ya.2,yc.2,ye.2]
    have a0 : L-1/50 ≤ a := by
      unfold b at b0
      unfold a
      rcases le_max_iff.mp tight with h|h
      · exact le_max_of_le_left (by linarith only [h,b0])
      exact le_max_of_le_right (by linarith only [h,b0,zw,be])
    have a1 : a ≤ L := max_le ha.2 hc.2
    have yform : y = other b e := by
      funext i
      fin_cases i <;> simp [other,b,e,v,← be,← ec,r]
    have xform : x = row (x 0) (x 2) := by
      funext i
      fin_cases i <;> simp [row,u,← xy,← zw,p]
    have either : (x=row a c ∨ x=row c a) ∧ ∃ n : ℕ, exp c = n := by
      unfold a c
      rcases le_total (x 0) (x 2) with l|l
      · rw [max_eq_right l,min_eq_left l]
        exact ⟨.inr xform,ix.1 _⟩
      rw [max_eq_left l,min_eq_right l]
      exact ⟨.inl xform,ix.1 _⟩
    have same : tilt x y = (2*(a+c)-(b+e))/3 ∧ value x y = chart a c b e := by
      rw [yform]
      rcases either.1 with f|f
      · rw [f]
        exact turn _ _ _ _
      rw [f,(turn _ _ _ _).1,(turn _ _ _ _).2,add_comm c a,sym]
      exact ⟨rfl,rfl⟩
    have left : b ≤ L := ya.2
    have right : e ≤ L := yb.2
    have hit : c = log 2 := two c (tilt x y) either.2 loT hiT
      (by linarith only [same.1,b0,e0,a1]) (by linarith only [same.1,left,right,a0])
    have bound := strict L a b e big a0 a1 b0 left e0 right
    have score : value x y = chart a (log 2) b e := same.2.trans (by rw [hit])
    refine ⟨by linarith only [bound,score,a1,left,right],?_⟩
    intro eq
    have f : a=L := by linarith only [eq,bound,score,a1,left,right]
    have g : b=L := by linarith only [eq,bound,score,a1,left,right]
    have k : e=L := by linarith only [eq,bound,score,a1,left,right]
    refine ⟨?_,?_⟩
    · simpa only [f,hit] using either.1
    simpa only [g,k] using yform
  let displaced := 3/2*log (q/(2*s))
  have trial (L : ℝ) (big : 50 ≤ L) : displaced ∈ Icc 0 L ∧
      q*L+ideal ≤ chart L displaced L L := by
    have low : 1 ≤ q/(2*s) := (one_le_div (by positivity)).mpr (by linarith only [sa,qa,lo])
    have high : q/(2*s) ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by linarith only [sa,qa,hi])
    have pos := Real.log_nonneg low
    have le := Real.log_le_log (by positivity) high
    refine ⟨⟨by unfold displaced; positivity,by unfold displaced; linarith only [big,le,log2l]⟩,?_⟩
    have eq : q/(2*s) = α/s := by rw [qa];field_simp
    have f : 2*displaced/3=log (α/s) := by unfold displaced;rw [eq]; ring
    have id : softplus (2*displaced/3) = -log s := by
      rw [softplus,f,Real.exp_log (by positivity),show 1+α/s=1/s by field_simp;linarith only [sa],
        Real.log_div one_ne_zero sp.ne',Real.log_one,zero_sub]
    have m : q*displaced-3*softplus (2*displaced/3) = 3*(α*log α+s*log s) := by
      rw [id,qa]
      unfold displaced
      rw [eq,Real.log_div ap.ne' sp.ne']
      linarith only [congrArg (· * log s) sa]
    unfold ideal chart
    rw [sub_self,show softplus 0 = log 2 by norm_num [softplus],show L+L = 2*L by ring,
      show (2*(L+displaced)-2*L)/3 = 2*displaced/3 by ring,fix (L+displaced)]
    linarith only [m,mul_nonneg sp.le (tiny (displaced-L)).1,
      mul_nonneg pp.le (tiny (-(2*L))).1,mul_nonneg qp.le (tiny (-(L+displaced))).1]
  refine ⟨transfer,labels,near,converge,fun L big => ⟨displaced,trial _ big⟩,winner,?_⟩
  intro L big x y hx hy ix iy fine
  have h := pin L big x y hx hy ix iy fine
  exact ⟨h.1,h.2,winner _ _ _⟩

end Proof.Aspect

namespace Proof

open Spec Real Set Aspect Ranks

variable {K : Type} [Field K] {d : ℕ}

private theorem chart_eq (L : ℝ) : aspectTwoWireOptimum L = optimum L := by
  unfold aspectTwoWireOptimum aspectTwoChart rectSiteWeight rectHorizWeight rectVertWeight
    optimum chart s p q
  rw [show (1:ℝ) + 2^2 = 5 by norm_num, show (1:ℝ) + 2 = 3 by norm_num]

/-- Two-to-one optimum with a reduced logarithmic threshold. -/
theorem AspectTwoLogFifty :
    ∀ (K : Type) [Field K] (d : ℕ), 50 ≤ Real.log (d : ℝ) →
    (∀ (X Y : Array4 K), ValidArray d X → ValidArray d Y →
      E_2_array 2 X Y ≤ aspectTwoWireOptimum (Real.log (d : ℝ)) ∧
      (E_2_array 2 X Y = aspectTwoWireOptimum (Real.log (d : ℝ)) ↔
        AspectTwoWinningPair d (flatteningRanks X) (flatteningRanks Y))) ∧
    ValidArray d (aspectTwoHalfWire K d) ∧
    ValidArray d (aspectTwoFullWire K d) ∧
    E_2_array 2 (aspectTwoHalfWire K d) (aspectTwoFullWire K d) =
      aspectTwoWireOptimum (Real.log (d : ℝ)) ∧
    (∃ x y : CutProfile,
      RectRealFaceRelaxation (Real.log (d : ℝ)) x ∧
      RectRealFaceRelaxation (Real.log (d : ℝ)) y ∧
      aspectTwoWireOptimum (Real.log (d : ℝ)) + (1 : ℝ) / 200000 < E_2 2 x y) := by
  intro K _ d big
  obtain ⟨eq,margin,screen⟩ := screenShort
  obtain ⟨transfer,_,bounds,_,witness,best,sharp⟩ := pinShort
  let L := log (d:ℝ)
  have hd : 2 ≤ d := by
    by_contra! h
    have e : d=0 ∨ d=1 := by omega
    rcases e with rfl|rfl <;> norm_num at big
  have lp : 0 ≤ L := by change 0 ≤ log d; linarith only [big]
  have directed (x y : CutProfile) (ax : RectRealFaceRelaxation L x) (ay : RectRealFaceRelaxation L y)
      (ix : Rigid x) (iy : Rigid y) (ord : y 5 ≤ x 5) :
      E_2 2 x y ≤ optimum L ∧ (E_2 2 x y = optimum L → Winner L x y) := by
    rw [(eq _ _).1]
    rcases lt_or_ge (value x y) (q*L+reserve) with h|h
    · have low := lt_of_lt_of_le h (sub_nonneg.mp (bounds _ lp).1)
      exact ⟨low.le,fun e => (low.ne e).elim⟩
    have close := screen L big x y ax ay ord h
    have final := sharp L big x y ax ay ix iy close
    exact ⟨final.1,final.2.mp⟩
  have solve (X Y : Shape) (hx : Fits d X) (hy : Fits d Y) :
      E_2 2 (logs X) (logs Y) ≤ optimum L ∧
      (E_2 2 (logs X) (logs Y) = optimum L ↔
        Winner L (logs X) (logs Y) ∨ Winner L (logs Y) (logs X)) := by
    obtain ⟨x,i⟩ := transfer d X hx
    obtain ⟨y,j⟩ := transfer d Y hy
    have back : Winner L (logs X) (logs Y) ∨ Winner L (logs Y) (logs X) →
        E_2 2 (logs X) (logs Y) = optimum L := by
      rintro (a|b)
      · exact (eq _ _).1.trans (best _ _ _ a)
      exact (eq _ _).2.trans ((eq _ _).1.trans (best _ _ _ b))
    rcases le_total (logs Y 5) (logs X 5) with ord|ord
    · have p := directed _ _ x y i j ord
      exact ⟨p.1,fun e => .inl (p.2 e),back⟩
    have p := directed _ _ y x j i ord
    have swap := (eq (logs X) (logs Y)).2
    exact ⟨le_trans swap.le p.1,fun e => .inr (p.2 (swap.symm.trans e)),back⟩
  have reject : ∃ x y : CutProfile, RectRealFaceRelaxation L x ∧ RectRealFaceRelaxation L y ∧
      optimum L+1/200000 < E_2 2 x y := by
    obtain ⟨c,⟨p,f⟩,w⟩ := witness L big
    refine ⟨row L c,other L L,?_,?_,?_⟩
    · have same (v : ℝ) (pos : 0 ≤ v) : Face v v 0 := by
        unfold Face
        rw [sub_self,abs_zero]
        exact ⟨le_rfl,add_nonneg pos pos⟩
      have ab : |L-c| ≤ L+c := abs_le.mpr ⟨by linarith only [lp],by linarith only [p]⟩
      have ba : |c-L| ≤ L+c := (abs_sub_comm c L).le.trans ab
      exact ⟨⟨⟨lp,le_rfl⟩,⟨lp,le_rfl⟩,⟨p,f⟩,⟨p,f⟩⟩,same L lp,same c p,
        ⟨ab,le_rfl⟩,⟨ba,(add_comm L c).le⟩⟩
    · simp [RectRealFaceRelaxation,Sites,Face,other,lp]
    have tiltEq : tilt (row L c) (other L L) = (2*(L+c)-(L+L))/3 := by
      change (s*(L-L+(L-L)+(c-L)+(c-L))+Proof.Aspect.p*(0-(L+L))+q*(L+c-0))/3 = _
      have a : 2*s+q=2 := by unfold s q;ring
      have b : 2*s+Proof.Aspect.p=1 := by unfold s Proof.Aspect.p;ring
      linarith only [congrArg (· * (L+c)) a,congrArg (· * (L+L)) b]
    have valueEq : value (row L c) (other L L) = chart L c L L := by
      rw [value,tiltEq]
      change s*(softplus (L-L)+softplus (L-L)+softplus (c-L)+softplus (c-L))+
        Proof.Aspect.p*softplus (0-(L+L))+q*softplus (L+c-0)-3*softplus _ = _
      rw [zero_sub,sub_zero]
      rfl
    have tiny : exp (-L) ≤ 1/10000000 := by
      rw [Real.exp_neg,← one_div]
      apply one_div_le_one_div_of_le (by norm_num)
      have z := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1+1) (Real.add_one_le_exp 1) 24
      rw [← Real.exp_nat_mul] at z
      push_cast at z
      exact le_trans (by norm_num : (10000000:ℝ) ≤ (1+1)^24)
        (z.trans (Real.exp_le_exp.mpr (by change 50 ≤ L at big;linarith only [big])))
    rw [(eq _ _).1,valueEq]
    linarith only [w,margin.1,tiny,(bounds L lp).2]
  have d0 : 0 < d := by omega
  have classify (X Y : Array4 K) (hx : ValidArray d X) (hy : ValidArray d Y) :
      E_2_array 2 X Y ≤ optimum L ∧ (E_2_array 2 X Y = optimum L ↔
        AspectTwoWinningPair d (flatteningRanks X) (flatteningRanks Y)) := by
    have h := solve _ _ (fits hx) (fits hy)
    rw [logCuts, logCuts, ordered hx hy d0, ordered hy hx d0] at h
    rw [stacked hx hy]
    exact h
  have half : ValidArray d (aspectTwoHalfWire K d) :=
    (wire K d d 2 d0 (by decide) le_rfl hd).1
  have full : ValidArray d (aspectTwoFullWire K d) :=
    (wire K d d d d0 d0 le_rfl le_rfl).2
  rw [chart_eq]
  refine ⟨classify, half, full, (classify _ _ half full).2.mpr (.inl ⟨.inl ?_, ?_⟩), reject⟩
  · change rawRanks (wireTensor K d 2) = _
    rw [wireRanks K d 2 d0 (by decide), Nat.mul_comm d 2]
    rfl
  change rawRanks (turnArray (wireTensor K d d)) = _
  rw [rotatedRanks K d d d0 d0, ← pow_two]
  rfl

end Proof

theorem Proof.AspectTwoTensorOptimum : Spec.AspectTwoTensorOptimum := Proof.AspectTwoLogFifty
