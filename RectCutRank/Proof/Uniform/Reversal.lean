import RectCutRank.Proof.Uniform.Data

namespace Proof.Uniform

open Real Set
open Proof.Aspect (Shape Fits Bounds)

theorem reversal (d n : ℕ)
    (hyp : (6 ≤ d ∧ 2 ≤ n) ∨ (7 ≤ d ∧ 1 ≤ n)) :
    (∀ i, Fits d (wires d n i)) ∧ cap d < spectral (wires d n) := by
  have pad (z n : ℝ) (h : (n=2 ∧ 22/9 ≤ z) ∨ (n=1 ∧ 21/8 ≤ z)) :
      let d := z^2
      let a := 2*n*d+d+1
      let h := 2*n*d+2*z
      let g := d^2+1
      let b := 2*n*d+4*d/g
      let c := 2*n*d+4*d^2/g
      5*(a+h)*(b+c)*(h^2-b*c) < 56*b*c*h*(a-h) := by
    dsimp only
    rcases h with ⟨rfl,h⟩|⟨rfl,h⟩
    · obtain ⟨w,hw,rfl⟩ := le_iff_exists_nonneg_add.mp h
      field_simp
      rw [← sub_pos]
      ring_nf
      positivity
    · obtain ⟨w,hw,rfl⟩ := le_iff_exists_nonneg_add.mp h
      field_simp
      rw [← sub_pos]
      ring_nf
      positivity
  have tl : 0 < t := by
    unfold t
    exact sub_pos.mpr ((Real.lt_sqrt (by norm_num)).mpr (by norm_num))
  have tu : t < 5/12 := by
    unfold t
    linarith only [(Real.sqrt_lt (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (0:ℝ) ≤ 17/12)).mpr
      (by norm_num)]
  -- Two rational bounds on log for x ≥ 1. Both are exact to second order at 1.
  have logs (x : ℝ) (h : 1 ≤ x) :
      2*(x-1)/(x+1) ≤ log x ∧ log x ≤ (x^2-1)/(2*x) := by
    have nonneg (f f' : ℝ → ℝ) (at1 : f 1 = 0)
        (diff : ∀ y : ℝ, 1 ≤ y → HasDerivAt f (f' y) y ∧ 0 ≤ f' y) :
        0 ≤ f x := by
      have m : MonotoneOn f (Ici 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 1)
          (fun y hy => (diff y hy).1.continuousAt.continuousWithinAt)
          (fun y hy => (diff y (interior_subset hy)).1.differentiableAt.differentiableWithinAt) ?_
        intro y hy
        have e := diff y (interior_subset hy)
        rw [e.1.deriv]
        exact e.2
      rw [← at1]
      exact m (mem_Ici.mpr le_rfl) (mem_Ici.mpr h) h
    constructor
    · apply sub_nonneg.mp
      refine nonneg (fun x => log x-2*(x-1)/(x+1))
        (fun x => (x-1)^2/(x*(x+1)^2)) (by norm_num) ?_
      intro y hy
      have p : 0 < y := zero_lt_one.trans_le hy
      refine ⟨?_,by positivity⟩
      have a := hasDerivAt_id' y
      convert (Real.hasDerivAt_log p.ne').sub (((a.sub_const 1).const_mul 2).div
        (a.add_const 1) (by positivity)) using 1
      field_simp
      ring
    · apply sub_nonneg.mp
      refine nonneg (fun x => (x^2-1)/(2*x)-log x)
        (fun x => (x-1)^2/(2*x^2)) (by norm_num) ?_
      intro y hy
      have p : 0 < y := zero_lt_one.trans_le hy
      refine ⟨?_,by positivity⟩
      have a := hasDerivAt_id' y
      convert ((((a.pow 2).sub_const 1).div (a.const_mul 2) (by positivity)).sub
        (Real.hasDerivAt_log p.ne')) using 1
      simp only [Pi.pow_apply]
      field_simp
      ring
  have ratio (a b c h : ℝ) (hp : 0 < h) (ha : h < a) (pb : 0 < b) (pc : 0 < c)
      (hb : b ≤ h) (hc : c ≤ h)
      (q : 5*(a+h)*(b+c)*(h^2-b*c) < 56*b*c*h*(a-h)) :
      0 < 2*(1-t)*log (a/h)+t*(log (b/h)+log (c/h)) := by
    have ap := hp.trans ha
    have lo : 2*(a-h)/(a+h) ≤ log (a/h) := by
      refine le_trans (le_of_eq ?_) (logs _ ((one_le_div hp).mpr ha.le)).1
      field_simp
    have hi (x : ℝ) (xp : 0 < x) (u : x ≤ h) :
        -(h^2-x^2)/(2*x*h) ≤ log (x/h) := by
      have p := (logs (h/x) ((one_le_div xp).mpr u)).2
      rw [Real.log_div hp.ne' xp.ne'] at p
      rw [Real.log_div xp.ne' hp.ne']
      have v : (h^2-x^2)/(2*x*h) = ((h/x)^2-1)/(2*(h/x)) := by field_simp
      rw [neg_div,v]
      linarith only [p]
    have val : 0 < 2*(1-5/12)*(2*(a-h)/(a+h)) +
        5/12*(-(h^2-b^2)/(2*b*h)+ -(h^2-c^2)/(2*c*h)) := by
      field_simp
      linarith only [q]
    have pos := Real.log_pos ((one_lt_div hp).mpr ha)
    have neg := add_nonpos (Real.log_nonpos (div_nonneg pb.le hp.le) ((div_le_one hp).mpr hb))
      (Real.log_nonpos (div_nonneg pc.le hp.le) ((div_le_one hp).mpr hc))
    linarith only [lo,hi b pb hb,hi c pc hc,val,
      mul_le_mul_of_nonneg_right tu.le pos.le,
      mul_le_mul_of_nonpos_right tu.le neg]
  have small (z n : ℝ) (h : (n=2 ∧ 22/9 ≤ z) ∨ (n=1 ∧ 21/8 ≤ z)) : 0 < gain z n := by
    have zp : 2 < z := by rcases h with g|g <;> linarith only [g.2]
    have pn : 0 < n := by rcases h with g|g <;> linarith only [g.1]
    have p : 0 < z := by linarith only [zp]
    have a : 2*z < z^2 + 1 := by nlinarith only [zp]
    have b : 4*z^2/((z^2)^2+1) ≤ 2*z := by
      rw [div_le_iff₀ (by positivity)]
      have w := pow_le_pow_left₀ (by norm_num) zp.le 3
      linarith only [mul_le_mul_of_nonneg_left w (sq_nonneg z),sq_nonneg z,p]
    have c : 4*(z^2)^2/((z^2)^2+1) ≤ 2*z := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right zp.le (sq_nonneg (z^2)),p]
    unfold gain
    dsimp only
    apply ratio _ _ _ _ (by positivity) (add_lt_add_right a _) (by positivity) (by positivity)
      (by linarith only [b]) (by linarith only [c])
    simpa only [add_assoc] using pad z n h
  -- Adding full perpendicular pairs interpolates each normalized rank
  -- toward its benchmark value. Log concavity preserves strict improvement.
  have interpolate (a b x : ℝ) (p : 0 < a) (ab : a ≤ b) (ax : 0 < a+x) :
      a/b * log ((a+x)/a) ≤ log ((b+x)/b) := by
    have q := p.trans_le ab
    have bx : 0 < b+x := by linarith only [ax,ab]
    have l := Real.log_le_sub_one_of_pos (div_pos (div_pos ax p) (div_pos bx q))
    have r := Real.log_le_sub_one_of_pos (div_pos one_pos (div_pos bx q))
    rw [Real.log_div (div_pos ax p).ne' (div_pos bx q).ne'] at l
    rw [Real.log_div one_ne_zero (div_pos bx q).ne',Real.log_one] at r
    have eq : a*((a+x)/a/((b+x)/b)-1)+(b-a)*(1/((b+x)/b)-1) = 0 := by
      field_simp
      ring
    apply le_of_mul_le_mul_left _ q
    rw [← mul_assoc,mul_div_cancel₀ _ q.ne']
    linarith only [mul_le_mul_of_nonneg_left l p.le,mul_le_mul_of_nonneg_left r (sub_nonneg.mpr ab),eq]
  have larger (z n m : ℝ) (p : 0 < z) (q : 0 < n) (le : n ≤ m) (given : 0 < gain z n) :
      0 < gain z m := by
    let d := z^2
    have dp : 0 < d := pow_pos p _
    let a := 2*n*d + 2*z
    let b := 2*m*d + 2*z
    have ap : 0 < a := by unfold a; positivity
    have ab : a ≤ b := by unfold a b; linarith only [mul_le_mul_of_nonneg_right le dp.le]
    have piece (x : ℝ) (xp : 0 < x) : a/b * log ((2*n*d+x)/a) ≤ log ((2*m*d+x)/b) := by
      have h := interpolate a b (x-2*z) ap ab (by unfold a; linarith only [xp,mul_pos q dp])
      rwa [show a+(x-2*z)=2*n*d+x by unfold a; ring,
        show b+(x-2*z)=2*m*d+x by unfold b; ring] at h
    refine lt_of_lt_of_le (mul_pos (div_pos ap (ap.trans_le ab)) given) ?_
    unfold gain
    dsimp only
    have one : 0 ≤ 1-t := by linarith only [tu]
    have A := mul_le_mul_of_nonneg_left (piece (d+1) (by positivity)) one
    have B := mul_le_mul_of_nonneg_left (piece (4*d/(d^2+1)) (by positivity)) tl.le
    have C := mul_le_mul_of_nonneg_left (piece (4*d^2/(d^2+1)) (by positivity)) tl.le
    unfold a b d at *
    linarith only [A,B,C]
  have dp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have dn : 0 < d := by omega
  have mp : 0 < radius d := by unfold radius; positivity
  let z := √(d:ℝ)
  have zp : 0 < z := Real.sqrt_pos.mpr dp
  have sq : z^2 = (d:ℝ) := Real.sq_sqrt dp.le
  have law : 2*s+t = 1 := by unfold s; ring
  have sumRule (R : Type) [CommSemiring R] (f : Shape → R) :
      (∑ i, f (wires d n i)) =
        (n:R)*f (P d)+n*f (Q d)+f (side₀ d)+f (side₁ d) := by
    simp only [wires,Fin.sum_univ_add,Fin.append_left,Fin.append_right]
    simp [Fin.sum_univ_succ,add_assoc]
  have fit (i : Fin (n+n+2)) : Fits d (wires d n i) := by
    have ge : 1 < d*d := (show 1 < 2*2 by decide).trans_le (Nat.mul_le_mul (by omega) (by omega))
    have le : d ≤ d*(d*d) := Nat.le_mul_of_pos_right _ (by omega)
    have h1 : 1 < d := by omega
    have good : ∀ i, Fits d (wires d n i) := by
      simp only [wires,Fin.forall_fin_add,Fin.append_left,Fin.append_right]
      refine ⟨⟨fun _ => ?_,fun _ => ?_⟩,?_⟩
      · simp [Fits,Bounds,P,ge.ne',ge.le,le,dn]
      · simp [Fits,Bounds,Q,ge.ne',ge.le,le,dn]
      intro j
      fin_cases j <;> simp [Fits,Bounds,side₀,side₁,h1.le,h1.ne',dn]
    exact good i
  have value : spectral (wires d n) - cap d = gain z n := by
    have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    let L := 2*(n:ℝ)*d
    let a := L+(d+1)
    let b := L+4*d/((d:ℝ)^2+1)
    let c := L+4*(d:ℝ)^2/((d:ℝ)^2+1)
    let h := L+2*z
    have lp : 0 < L := by unfold L; positivity
    have ap : 0 < a := by unfold a; positivity
    have bp : 0 < b := by unfold b; positivity
    have cp : 0 < c := by unfold c; positivity
    have hp : 0 < h := by unfold h; positivity
    have volumeA : (A (pack (wires d n)):ℝ) = a^4 := by
      unfold A pack
      rw [sumRule ℕ (fun x => x.1),sumRule ℕ (fun x => x.2.1),
        sumRule ℕ (fun x => x.2.2.1),sumRule ℕ (fun x => x.2.2.2.1)]
      simp only [P,Q,side₀,side₁,a,L]
      push_cast
      ring
    have volumeB : (B (pack (wires d n)):ℝ) = (b*radius d)*(c*radius d) := by
      unfold B pack
      rw [sumRule ℕ (fun x => x.2.2.2.2.1),sumRule ℕ (fun x => x.2.2.2.2.2)]
      simp only [P,Q,side₀,side₁,b,c,L,radius]
      push_cast
      field_simp
      ring
    have full (x : Shape) (a : A x = d^4) (b : B x = d^2) : rate x = d := by
      rw [rate,price,a,b,Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow]
      conv_rhs => rw [← Real.exp_log dp]
      congr 1
      push_cast
      linarith only [congrArg (· * log (d:ℝ)) law]
    have side (x : Shape) (a : A x = d^2) (b : B x = d) : rate x = z := by
      rw [rate,price,a,b,Nat.cast_pow,Real.log_pow]
      conv_rhs => rw [← Real.exp_log zp]
      congr 1
      rw [show log z = log d /2 from Real.log_sqrt dp.le]
      push_cast
      linarith only [congrArg (· * log (d:ℝ)) law]
    have eq : total (wires d n) = h := by
      rw [total,sumRule ℝ rate,
        full (P d) (by simp only [A,P]; ring) (by simp [B,P,pow_two]),
        full (Q d) (by simp only [A,Q]; ring) (by simp [B,Q,pow_two]),
        side (side₀ d) (by simp [A,side₀,pow_two]) (by simp [B,side₀]),
        side (side₁ d) (by simp [A,side₁,pow_two]) (by simp [B,side₁])]
      unfold h L
      ring
    rw [spectral,price,eq,volumeA,volumeB,Real.log_pow,
      Real.log_mul (mul_pos bp mp).ne' (mul_pos cp mp).ne',
      Real.log_mul bp.ne' mp.ne',Real.log_mul cp.ne' mp.ne',cap]
    unfold gain
    dsimp only
    rw [sq]
    change s*(↑(4:ℕ)*log a)+t*((log b+log (radius d))+(log c+log (radius d))) -
        2*log h - 2*t*log (radius d) =
      2*(1-t)*log (a/h)+t*(log (b/h)+log (c/h))
    rw [Real.log_div ap.ne' hp.ne',Real.log_div bp.ne' hp.ne',Real.log_div cp.ne' hp.ne']
    push_cast
    unfold s
    ring
  refine ⟨fit,sub_pos.mp ?_⟩
  rw [value]
  rcases hyp with ⟨h,n0⟩ | ⟨h,n0⟩
  · have zs : 22/9 ≤ z := by
      have q : 6 ≤ (d:ℝ) := by exact_mod_cast h
      nlinarith only [zp,sq,q]
    exact larger z 2 n zp (by norm_num) (by exact_mod_cast n0) (small _ _ (Or.inl ⟨rfl,zs⟩))
  · have zs : 21/8 ≤ z := by
      have q : 7 ≤ (d:ℝ) := by exact_mod_cast h
      nlinarith only [zp,sq,q]
    exact larger z 1 n zp (by norm_num) (by exact_mod_cast n0) (small _ _ (Or.inr ⟨rfl,zs⟩))

end Proof.Uniform
