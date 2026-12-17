import RectCutRank.Proof.Chart

namespace Proof.Aspect

open Spec Real Set Filter Topology

theorem pin :
    (∀ d : ℕ, ∀ v : Shape, Fits d v → RectRealFaceRelaxation (log d) (logs v) ∧ Rigid (logs v)) ∧
    (∀ d : ℕ, 2 ≤ d → Fits d (d,d,2,2,1,d*2) ∧ Fits d (d,d,d,d,d*d,1) ∧
      Winner (log d) (logs (d,d,2,2,1,d*2)) (logs (d,d,d,d,d*d,1))) ∧
    (∀ L : ℝ, 0 ≤ L → 0 ≤ optimum L-(q*L+reserve) ∧
        optimum L-(q*L+reserve) ≤ 6*exp (-L)) ∧
    Tendsto (fun L => optimum L-q*L) atTop (𝓝 reserve) ∧
    (∀ L : ℝ, 600 ≤ L → ∃ c ∈ Icc 0 L, q*L+ideal ≤ chart L c L L) ∧
    (∀ L : ℝ, ∀ x y, Winner L x y → value x y = optimum L) ∧
    (∀ L : ℝ, 600 ≤ L → ∀ x y : CutProfile, RectRealFaceRelaxation L x → RectRealFaceRelaxation L y →
      Rigid x → Rigid y → Fine L x y →
      value x y ≤ optimum L ∧ (value x y = optimum L ↔ Winner L x y)) := by
  have transfer (d : ℕ) (v : Shape) (good : Fits d v) :
      RectRealFaceRelaxation (log d) (logs v) ∧ Rigid (logs v) := by
    rcases v with ⟨a,b,c,e,u,v⟩
    obtain ⟨pa,pb,pc,pe,da,db,dc,de,ab,ce,bc,ea,j,k⟩ := good
    have pu : 0 < u := Nat.pos_of_ne_zero (fun eq => by
      have z := ab.1
      rw [eq,mul_zero] at z
      exact pa.not_ge z)
    have pv : 0 < v := Nat.pos_of_ne_zero (fun eq => by
      have z := bc.1
      rw [eq,mul_zero] at z
      exact pb.not_ge z)
    have side {i : ℕ} (p : 0 < i) (s : i ≤ d) : log i ∈ Icc 0 (log d) :=
      ⟨Real.log_nonneg (by exact_mod_cast p),Real.log_le_log (Nat.cast_pos.mpr p) (Nat.cast_le.mpr s)⟩
    have add {i j r : ℕ} (p : 0 < i) (q : 0 < j) (t : 0 < r) (z : i ≤ j*r) :
        log i ≤ log j+log r := by
      rw [← Real.log_mul (Nat.cast_pos.mpr q).ne' (Nat.cast_pos.mpr t).ne',← Nat.cast_mul]
      exact Real.log_le_log (Nat.cast_pos.mpr p) (Nat.cast_le.mpr z)
    have face {i j r : ℕ} (p : 0 < i) (q : 0 < j) (t : 0 < r) (z : Bounds i j r) :
        Face (log i) (log j) (log r) := by
      refine ⟨abs_le.mpr ⟨?_,?_⟩,add t p q z.2.2⟩
      · linarith only [add q p t z.2.1]
      linarith only [add p q t z.1]
    have one {i : ℕ} (p : 0 < i) (h : log i = 0) : i=1 := by
      have m := Real.exp_log (show 0 < (i:ℝ) from Nat.cast_pos.mpr p)
      rw [h,Real.exp_zero] at m
      exact_mod_cast m.symm
    have tie {i j : ℕ} (h : Bounds i j 1) : i=j := by
      obtain ⟨a,b,_⟩ := h
      rw [mul_one] at a b
      exact le_antisymm a b
    refine ⟨⟨⟨side pa da,side pb db,side pc dc,side pe de⟩,
      face pa pb pu ab,face pc pe pu ce,face pb pc pv bc,face pe pa pv ea⟩,?_,?_,?_⟩
    · intro i
      have pos (m : ℕ) (p : 0 < m) : ∃ n : ℕ, exp (log m) = n :=
        ⟨m,Real.exp_log (Nat.cast_pos.mpr p)⟩
      fin_cases i
      · exact pos a pa
      · exact pos b pb
      · exact pos c pc
      · exact pos e pe
      · exact pos u pu
      exact pos v pv
    · intro h
      have z := one pu h
      have f := j z
      subst u
      change log a = log b ∧ log c = log e ∧ log v = log a+log c
      rw [f,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),tie ab,tie ce]
      exact ⟨rfl,rfl,rfl⟩
    intro h
    have z := one pv h
    have f := k z
    subst v
    change log a = log e ∧ log b = log c ∧ log u = log a+log b
    rw [f,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),tie ea,tie bc,add_comm (log _)]
    exact ⟨rfl,rfl,rfl⟩
  have labels (d : ℕ) (hd : 2 ≤ d) :
      Fits d (d,d,2,2,1,d*2) ∧ Fits d (d,d,d,d,d*d,1) ∧
      Winner (log d) (logs (d,d,2,2,1,d*2)) (logs (d,d,d,d,d*d,1)) := by
    have p : 0 < d := by omega
    have base (i : ℕ) (p : 0 < i) : Bounds i i 1 :=
      ⟨(mul_one _).ge,(mul_one _).ge,Nat.mul_pos p p⟩
    have join (i j : ℕ) (p : 0 < i) (q : 0 < j) : Bounds i j (i*j) := by
      have a : i ≤ i*j := Nat.le_mul_of_pos_right i q
      have b : j ≤ i*j := Nat.le_mul_of_pos_left j p
      exact ⟨a.trans (Nat.le_mul_of_pos_left _ q),b.trans (Nat.le_mul_of_pos_left _ p),le_rfl⟩
    have u := join d 2 p (by decide)
    have v := join d d p p
    have k : Bounds 2 d (d*2) := by rw [Nat.mul_comm]; exact join _ _ (by decide) p
    refine ⟨⟨p,p,by decide,by decide,le_rfl,le_rfl,hd,hd,base d p,base 2 (by decide),
      u,k,fun _ => rfl,fun h => h.symm⟩,
      ⟨p,p,p,p,le_rfl,le_rfl,le_rfl,le_rfl,v,v,base d p,base d p,fun h => h.symm,fun _ => rfl⟩,?_⟩
    refine ⟨.inl ?_,?_⟩
    · simp [logs,row,Real.log_mul (by positivity : (d:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0)]
    simp [logs,other,Real.log_mul (by positivity : (d:ℝ) ≠ 0) (by positivity : (d:ℝ) ≠ 0)]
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
  have farlo (x : ℝ) (h : 100 ≤ x) : 95/100 ≤ sig x := by
    unfold sig
    rw [le_div_iff₀ (by positivity)]
    linarith only [Real.add_one_le_exp x,h]
  have farhi (x : ℝ) (h : x ≤ -100) : sig x ≤ 5/100 := by
    have g := farlo (-x) (by linarith only [h])
    rw [reflection] at g
    linarith only [g]
  have log2p := Real.log_pos (show (1:ℝ)<2 by norm_num)
  have log2l : log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have strict (L a b e : ℝ) (big : 600 ≤ L)
      (a0 : L-1/50 ≤ a) (a1 : a ≤ L) (b0 : L-1/100 ≤ b) (b1 : b ≤ L)
      (e0 : L-1/100 ≤ e) (e1 : e ≤ L) :
      ((L-a)+(L-b)+(L-e))/10 ≤ optimum L-chart a (log 2) b e := by
    let c := log 2
    have coeffA : 1/10 ≤ s*(sig (a-b)+sig (a-e))+q*sig (a+c)-2*sig t₀ := by
      have u := nearlo (a-b) (by linarith only [a0,b1])
      have v := nearlo (a-e) (by linarith only [a0,e1])
      have w := farlo (a+c) (by change 100 ≤ a+log 2;linarith only [a0,big,log2p])
      linarith only [mul_le_mul_of_nonneg_left (add_le_add u v) sp.le,sa,qa,lo,hi,
        mul_le_mul_of_nonneg_left w qp.le,origin.2]
    have coeffB (x : ℝ) (h : L-1/100 ≤ x) :
        1/10 ≤ sig t₀ -s*(sig (a-x)+sig (c-x))-p*sig (-(b+e)) := by
      have u := nearhi (a-x) (by linarith only [h,a1])
      have v := farhi (c-x) (by change log 2-x ≤ -100;linarith only [h,big,log2l])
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
  have winner (L : ℝ) (x y : CutProfile) (w : Winner L x y) : value x y = optimum L := by
    rcases w with ⟨rfl|rfl,rfl⟩
    · exact (turn _ _ _ _).2
    exact (turn _ _ _ _).2.trans (sym _ _ _ _)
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
  have edge (L : ℝ) :
      optimum L-(q*L+reserve) =
        2*s*softplus (log 2-L)+p*softplus (-(2*L))+q*softplus (-(L+log 2)) := by
    unfold optimum chart reserve
    rw [sub_self,show softplus 0 = log 2 by norm_num [softplus],show L+L = 2*L by ring,
      show (2*(L+log 2)-2*L)/3 = 2*log 2/3 by ring,fix (L+log 2)]
    linarith only [congrArg (· * log 2) h2]
  have near (L : ℝ) (lp : 0 ≤ L) : 0 ≤ optimum L-(q*L+reserve) ∧
      optimum L-(q*L+reserve) ≤ 6*exp (-L) := by
    rw [edge]
    have a := tiny (log 2-L)
    have b := tiny (-(2*L))
    have c := tiny (-(L+log 2))
    constructor
    · exact add_nonneg (add_nonneg (mul_nonneg (by positivity) a.1) (mul_nonneg pp.le b.1))
        (mul_nonneg qp.le c.1)
    have e : exp (log 2-L) = 2*exp (-L) := by rw [sub_eq_add_neg,Real.exp_add,Real.exp_log (by norm_num)]
    have b' := b.2.trans (Real.exp_le_exp.mpr (show -(2*L) ≤ -L by linarith only [lp]))
    have c' := c.2.trans (Real.exp_le_exp.mpr (show -(L+log 2) ≤ -L by linarith only [log2p]))
    linarith only [mul_le_mul_of_nonneg_left (a.2.trans_eq e) sp.le,
      mul_le_mul_of_nonneg_left b' pp.le,mul_le_mul_of_nonneg_left c' qp.le,
      congrArg (· * exp (-L)) mass,Real.exp_pos (-L)]
  have converge : Tendsto (fun L => optimum L-q*L) atTop (𝓝 reserve) := by
    have z : Tendsto (fun L => optimum L-(q*L+reserve)) atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ (show Tendsto (fun L => 6*exp (-L)) atTop (𝓝 0) by
        simpa only [mul_zero] using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul 6)
      · filter_upwards [eventually_ge_atTop 0] with L lp
        exact (near L lp).1
      filter_upwards [eventually_ge_atTop 0] with L lp
      exact (near L lp).2
    simpa only [zero_add,← sub_sub,sub_add_cancel] using z.add_const reserve
  have pin (L : ℝ) (big : 600 ≤ L) (x y : CutProfile)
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
  have trial (L : ℝ) (big : 600 ≤ L) : displaced ∈ Icc 0 L ∧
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
