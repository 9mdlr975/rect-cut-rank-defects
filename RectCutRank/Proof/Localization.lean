import RectCutRank.Proof.Chart

namespace Proof.Aspect

open Spec Real Set Filter Topology

theorem localize :
    (∀ x y : CutProfile, E_2 2 x y = value x y ∧ E_2 2 x y = E_2 2 y x) ∧
    (1/100000 < ideal-reserve ∧ ideal-reserve ≤ 1/3000) ∧
    ∀ L : ℝ, 600 ≤ L → ∀ x y : CutProfile, RectRealFaceRelaxation L x → RectRealFaceRelaxation L y →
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
  have rep (x y : CutProfile) : E_2 2 x y = value x y ∧ E_2 2 x y = E_2 2 y x := by
    have eq (a b : ℝ) : log (exp a+exp b) = b+softplus (a-b) := by
      have e : exp a+exp b = exp b*(1+exp (a-b)) := by
        rw [mul_add,mul_one,← Real.exp_add,show b+(a-b)=a by ring,add_comm]
      unfold softplus
      rw [e,Real.log_mul (by positivity) (by positivity),Real.log_exp]
    have id (x : CutProfile) : rectPrice 2 x = C x := by
      have h : (1:ℝ)+2^2 = 5 := by norm_num
      unfold rectPrice rectSiteWeight rectHorizWeight rectVertWeight C total s p q
      rw [h]
      ring
    have add : C (stackPair x y) = C y + C (fun i => softplus (x i-y i)) := by
      simp only [C,total,stackPair,eq]
      ring
    have dif : C x/3-C y/3 = tilt x y := by
      simp only [tilt,C,total,Pi.sub_apply]
      ring
    constructor
    · rw [E_2,id,id,id,show (2:ℝ)+1=3 by norm_num,add,eq,dif,value]
      ring
    rw [E_2,E_2,add_comm (exp _),show stackPair x y=stackPair y x by
      funext i
      rw [stackPair,stackPair,add_comm]]
  have softbound (x : ℝ) : max 0 x ≤ softplus x ∧ softplus x ≤ max 0 x+1 := by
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
    linarith only [u, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have coarse : ∀ L : ℝ, 600 ≤ L → ∀ x y : CutProfile, RectRealFaceRelaxation L x → RectRealFaceRelaxation L y →
      y 5 ≤ x 5 → q*L-3 ≤ value x y → Coarse L x y := by
    intro L big x y ax ay ord pay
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
    have main : C (fun i => softplus (x i-y i)) ≤ P+3 := by
      have step (i) := (softbound (x i-y i)).2
      unfold P plus C total
      linarith only [mass,mul_le_mul_of_nonneg_left (step 0) sp.le,mul_le_mul_of_nonneg_left (step 1) sp.le,
        mul_le_mul_of_nonneg_left (step 2) sp.le,mul_le_mul_of_nonneg_left (step 3) sp.le,
        mul_le_mul_of_nonneg_left (step 4) pp.le,mul_le_mul_of_nonneg_left (step 5) qp.le]
    have mh := max_le_iff.mp (softbound (tilt x y)).1
    unfold tilt at mh
    unfold value tilt at pay
    have P0 : q*L-6 ≤ P := by linarith only [main,pay,mh.1]
    have N0 : q*L-6 ≤ N := by linarith only [main,pay,mh.2,eq]
    have zle (i) (p : 0 ≤ x i) (q : 0 ≤ y i) : z i ≤ x i :=
      max_le p (sub_le_self _ q)
    have zl : Z ≤ X := add_le_add (add_le_add (add_le_add
      (zle 0 a.1 A.1) (zle 1 b.1 B.1)) (zle 2 c.1 D.1)) (zle 3 e.1 E.1)
    have P1 : P ≤ 6/5*X := by
      change s*Z+p*z 4+q*z 5 ≤ _
      have bound : s + p/2 + q/2 ≤ 6/5 := by linarith only [sa,pa,qa,hi]
      linarith only [mul_le_mul_of_nonneg_left zl sp.le,
        mul_le_mul_of_nonneg_left (zle 4 xu yu) pp.le,mul_le_mul_of_nonneg_left (zle 5 xv yv) qp.le,
        mul_le_mul_of_nonneg_left gu pp.le,mul_le_mul_of_nonneg_left gv qp.le,
        mul_le_mul_of_nonneg_right bound xn]
    have base : 123/100*L ≤ q*L := mul_le_mul_of_nonneg_right (by linarith only [lo,qa]) lp.le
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
      have g := mul_le_mul_of_nonneg_right (show s ≤ 39/100 by linarith only [sa,lo]) lp.le
      linarith only [N0,base,big,short,mul_lt_mul_of_pos_left XL sp,g]
    have N1 : N ≤ s*total w+p*(2*L-x 4) := by
      change s*total w+p*max 0 (y 4-x 4)+q*max 0 (y 5-x 5) ≤ _
      rw [max_eq_right (sub_nonneg.mpr neg),max_eq_left (sub_nonpos.mpr ord),mul_zero,add_zero]
      exact add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_right cu _) pp.le) _
    have Xcap : X ≤ 2*L+20 := by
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
      have z : p*x 4 + s*(x i+x j) ≤ 6 := by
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
    have sum : U+V+Y+y 5 ≤ 150 := by
      have a := mul_le_mul_of_nonneg_left N0 ap.le
      have b := mul_le_mul_of_nonneg_left P0 sp.le
      rw [sa] at b
      linarith only [support,a,b,congrArg (α * ·) eq]
    have neg4 : x 4-y 4 ≤ -100 := by
      change x 4+(2*L-y 4)+V+Y+y 5 ≤ 150 at sum
      linarith only [sum,big,vp,y0,yv]
    have pos5 : 100 ≤ x 5-y 5 := by
      have cap : Z ≤ 150 := by linarith only [sum,up,vp,y0,small]
      by_contra! no
      linarith only [P0,base,big,form,mul_le_mul_of_nonneg_left no.le qp.le,
        mul_le_mul_of_nonneg_left cap sp.le,qa,sa,hi,lo]
    have s0 : x 5 ≤ L+10 := by linarith only [Xcap,show 2*x 5 ≤ X from gv]
    have yr (i j : Fin 6) (g : y i ≤ L) (h : y j ≤ L) : y i+y j ≤ 2*L :=
      by linarith only [g,h]
    have t0 : X-total y ≤ 2*x 5-4*L+150 := by
      have s1 : V+Y ≤ 150 := by linarith only [sum,up,yv]
      unfold Y V at s1
      linarith only [s1]
    have pair (u v r w : ℝ) (t : u+v+r+w ≤ 2*x 5-4*L+150) (l : -2*L+x 5 ≤ r+w) : min u v ≤ -100 := by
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
  have ratio : ideal-reserve = 3*(top-J t₀) := by
    change 3*top+2*s*log 2 - (2*log 2-3*softplus t₀) = 3*(top-J t₀)
    unfold J
    rw [sa]
    unfold t₀
    ring
  have limit : 1/100000 < ideal-reserve ∧ ideal-reserve ≤ 1/3000 := by
    rw [ratio]
    constructor
    · have dist : (4/1000)^2 ≤ (α-sig t₀)^2 := pow_le_pow_left₀ (by norm_num)
        (by linarith only [lo,origin.2]) 2
      linarith only [dist,stable t₀]
    let z := sig t₀
    have z0 : 0 < z := prob t₀
    have z1 : 0 < 1-z := cp t₀
    have a := Real.log_le_sub_one_of_pos (div_pos ap z0)
    have b := Real.log_le_sub_one_of_pos (div_pos sp z1)
    rw [Real.log_div ap.ne' z0.ne'] at a
    rw [Real.log_div sp.ne' z1.ne'] at b
    have e : α*(α/z-1)+s*(s/(1-z)-1) = (α-z)^2/(z*(1-z)) := by
      rw [sa]
      field_simp
      ring
    have f : (α-z)^2/(z*(1-z)) ≤ 1/9000 := by
      rw [div_le_iff₀ (by positivity)]
      have h : α-z ≤ 47/10000 := by unfold z; linarith only [hi,origin.1]
      have g : 0 ≤ α-z := by unfold z; linarith only [lo,origin.2]
      have j : 6134/10000 ≤ z := origin.1
      have k : 3864/10000 ≤ 1-z := by unfold z;linarith only [origin.2]
      linarith only [pow_le_pow_left₀ g h 2,mul_le_mul j k (by norm_num) z0.le]
    rw [splitJ]
    unfold top
    linarith only [e,f,mul_le_mul_of_nonneg_left a ap.le,mul_le_mul_of_nonneg_left b sp.le]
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
  have tiny (x : ℝ) (h : 100 ≤ |x|) : tail x ≤ ε := by
    have p : 1000000 ≤ exp |x| := by
      have q := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10+1) (Real.add_one_le_exp 10) 10
      rw [← Real.exp_nat_mul] at q
      push_cast at q
      exact le_trans (by norm_num : (1000000:ℝ) ≤ (10+1)^10)
        (q.trans (Real.exp_le_exp.mpr (by linarith only [h])))
    have u := Real.log_le_sub_one_of_pos (show 0 < 1+exp (-|x|) by positivity)
    unfold tail
    refine u.trans ?_
    rw [add_sub_cancel_left,Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) p
  have pair (x y : ℝ) (h : min x y ≤ -100) :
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
  have reserveBound : -3 ≤ reserve := by
    have h := Real.log_pos (by norm_num : (1:ℝ) < 2)
    have e := (softbound (2*log 2/3)).2
    rw [max_eq_right (by positivity)] at e
    unfold reserve
    linarith only [e]
  refine ⟨rep,limit,?_⟩
  intro L big x y hx hy ord win
  have coarse := coarse L big x y hx hy ord (by linarith only [win,reserveBound])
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
