import RectCutRank.Proof.Binary.Envelope1
import RectCutRank.Proof.Binary.Envelope2
import RectCutRank.Proof.Binary.Envelope3
import RectCutRank.Proof.Binary.Envelope4

namespace Proof.Binary.Diagram.Envelope

open Real Set
open Proof.Aspect (Shape)

theorem envelope :
    (∀ F ∈ finalists, F.1 ∈ catalogue ∧ F.2 ∈ catalogue) ∧
    (∀ R : ℝ, 1 ≤ R → ∀ x ∈ catalogue, ∀ y ∈ catalogue,
      (∀ F ∈ finalists, related F (x,y) = true → gap R (x,y) = gap R F) ∧
      ∃ F ∈ finalists, related F (x,y) = true ∨ gap R (x,y) < gap R F) := by
  have table : scan = true :=
    all_rows (fun x => catalogue.all fun y => audit (x,y)) scan1 scan2 scan3 scan4
  have members : ∀ F ∈ finalists, F.1 ∈ catalogue ∧ F.2 ∈ catalogue := by
    have u : (finalists.all fun f => decide (f.1 ∈ catalogue ∧ f.2 ∈ catalogue)) = true := by decide
    exact fun f h => of_decide_eq_true (List.all_eq_true.mp u f h)
  have positive (x : Shape) (h : x ∈ catalogue) : Positive x := by
    let ok := fun x : Shape => decide (0 < x.1 ∧ 0 < x.2.1 ∧ 0 < x.2.2.1 ∧ 0 < x.2.2.2.1 ∧
      0 < horizontal x ∧ 0 < vertical x)
    have all : catalogue.all ok = true := by dsimp [ok]; decide
    rcases x with ⟨a,b,c,d,u,v⟩
    exact of_decide_eq_true (List.all_eq_true.mp all _ h)
  have plus {x y : Shape} (a : Positive x) (b : Positive y) : Positive (add x y) := by
    rcases x with ⟨i,j,k,l,u,v⟩
    rcases y with ⟨i',j',k',l',u',v'⟩
    obtain ⟨a,b,c,d,e,f⟩ := a
    exact ⟨Nat.add_pos_left a _,Nat.add_pos_left b _,Nat.add_pos_left c _,Nat.add_pos_left d _,
      Nat.add_pos_left e _,Nat.add_pos_left f _⟩
  have clear (l r : Node) (x : Shape) (ok : Positive x) :
      0 < (price l r x : ℝ) ∧ (0 < l.2 → 0 < r.2 →
        log (price l r x) = 2*(l.2:ℝ)*r.2*quad (atNode l) (atNode r) x) := by
    have pos : 0 < (siteProd x : ℝ) ∧ 0 < (horizontal x : ℝ) ∧ 0 < (vertical x : ℝ) := by
      rcases x with ⟨a,b,c,d,u,v⟩
      obtain ⟨pa,pb,pc,pd,pu,pv⟩ := ok
      simp only [siteProd,horizontal,vertical]
      exact ⟨Nat.cast_pos.mpr (by positivity),Nat.cast_pos.mpr pu,Nat.cast_pos.mpr pv⟩
    obtain ⟨i,j,k⟩ := pos
    unfold price
    rw [← pow_mul,← pow_add,← pow_mul]
    push_cast
    refine ⟨by positivity,fun hl hr => ?_⟩
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_pow,Real.log_pow,Real.log_pow]
    have p : 0 < (l.2 : ℝ) := Nat.cast_pos.mpr hl
    have q : 0 < (r.2 : ℝ) := Nat.cast_pos.mpr hr
    unfold quad atNode
    push_cast
    field_simp
    ring
  refine ⟨members,?_⟩
  · intro R hR
    -- The table uses rational interval endpoints to cover a real parameter.
    -- The actual aspect ratio need not be rational.
    let H := √(1+R^2)
    let t := (1+R-H)/(H-1)
    have sq : H^2 = 1+R^2 := Real.sq_sqrt (by positivity)
    have hp : 1 < H := by
      unfold H
      exact (Real.lt_sqrt (by norm_num)).mpr (by nlinarith only [hR])
    have h1 := sub_pos.mpr hp
    have t0 : 0 < t := div_pos (by nlinarith only [sq,hR,hp]) h1
    have t1 : t ≤ 3/2 := by
      rw [show t = (1+R-H)/(H-1) from rfl,div_le_iff₀ h1]
      by_contra! e
      have a : 5*H < 2*R+5 := by linarith only [e]
      nlinarith only [mul_self_lt_mul_self (by linarith only [hp] : 0 ≤ 5*H) a,
        mul_le_mul_of_nonneg_right hR (by linarith only [hR] : 0 ≤ R),hR,sq]
    have atZero : atNode zero = 0 := by norm_num [atNode,zero]
    have atTop : atNode top = 3/2 := by norm_num [atNode,top]
    have scale (x : Shape) : cost R x = (H-1)/2 * quad t t x := by
      have a : (H-1)*t = 1+R-H := mul_div_cancel₀ _ h1.ne'
      have b : (H-1)*t^2 = 2*(H-R) := by
        apply mul_left_cancel₀ h1.ne'
        rw [show (H-1)*((H-1)*t^2) = ((H-1)*t)^2 by ring,a]
        linarith only [sq]
      change (1+R-H)/2*log (siteProd x)+(H-R)*log (horizontal x)+(H-1)*log (vertical x) = _
      unfold quad
      linarith only [congrArg (· * log (siteProd x)) a,congrArg (· * log (horizontal x)) b]
    -- A quadratic is a nonnegative combination of its three Bernstein
    -- coefficients on a closed interval. The middle coefficient uses l,r.
    have interpolate (x : Shape) (l r : ℝ) :
        (r-l)^2*quad t t x =
          (r-t)^2*quad l l x + 2*(r-t)*(t-l)*quad l r x + (t-l)^2*quad r r x := by
      unfold quad
      ring
    have compare (l r : Node) (hl : 0 < l.2) (hr : 0 < r.2)
        (sep : atNode l < atNode r) (left : atNode l < t) (right : t ≤ atNode r)
        (a x b y : Shape) (pa : Positive a) (px : Positive x) (pb : Positive b) (py : Positive y)
        (h : curve l r a x b y = true) : cost R b - cost R y < cost R a - cost R x := by
      let u := atNode l
      let v := atNode r
      have step (i j : Node) (pi : 0 < i.2) (pj : 0 < j.2) (h : test i j a x b y = true) :
          quad (atNode i) (atNode j) b - quad (atNode i) (atNode j) y ≤
          quad (atNode i) (atNode j) a - quad (atNode i) (atNode j) x := by
        have ca := clear i j a pa
        have cb := clear i j b pb
        have cx := clear i j x px
        have cy := clear i j y py
        have le := Real.log_le_log (mul_pos cb.1 cx.1)
          (show (price i j b:ℝ)*price i j x ≤ (price i j a:ℝ)*price i j y by
            exact_mod_cast (of_decide_eq_true h : price i j b*price i j x ≤ price i j a*price i j y))
        rw [Real.log_mul cb.1.ne' cx.1.ne',Real.log_mul ca.1.ne' cy.1.ne',
          cb.2 pi pj,cx.2 pi pj,ca.2 pi pj,cy.2 pi pj] at le
        apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*(i.2:ℝ)*j.2)
        linarith only [le]
      have strict (i j : Node) (pi : 0 < i.2) (pj : 0 < j.2) (h : beat i j a x b y = true) :
          quad (atNode i) (atNode j) b - quad (atNode i) (atNode j) y <
          quad (atNode i) (atNode j) a - quad (atNode i) (atNode j) x := by
        have ca := clear i j a pa
        have cb := clear i j b pb
        have cx := clear i j x px
        have cy := clear i j y py
        have le := Real.log_lt_log (mul_pos cb.1 cx.1)
          (show (price i j b:ℝ)*price i j x < (price i j a:ℝ)*price i j y by
            exact_mod_cast (of_decide_eq_true h : price i j b*price i j x < price i j a*price i j y))
        rw [Real.log_mul cb.1.ne' cx.1.ne',Real.log_mul ca.1.ne' cy.1.ne',
          cb.2 pi pj,cx.2 pi pj,ca.2 pi pj,cy.2 pi pj] at le
        apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 2*(i.2:ℝ)*j.2)
        linarith only [le]
      simp only [curve,Bool.and_eq_true] at h
      have o := mul_le_mul_of_nonneg_left (step l l hl hl h.1.1) (sq_nonneg (v-t))
      have e := mul_le_mul_of_nonneg_left (step l r hl hr h.1.2)
        (show 0 ≤ 2*(v-t)*(t-u) from mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr right))
          (sub_nonneg.mpr left.le))
      have g := mul_lt_mul_of_pos_left (strict r r hr hr h.2) (sq_pos_of_pos (sub_pos.mpr left))
      rw [scale,scale,scale,scale,← mul_sub,← mul_sub]
      apply mul_lt_mul_of_pos_left _ (by positivity)
      apply lt_of_mul_lt_mul_left _ (sq_nonneg (v-u))
      unfold u v at *
      linarith only [o,e,g,interpolate a (atNode l) (atNode r),interpolate x (atNode l) (atNode r),
        interpolate b (atNode l) (atNode r),interpolate y (atNode l) (atNode r)]
    intro x hx y hy
    have px := positive _ hx
    have py := positive _ hy
    have tied (F : Duel) (hf : F ∈ finalists) (eq : related F (x,y) = true) :
        gap R (x,y) = gap R F := by
      rcases F with ⟨a,b⟩
      have pa := positive a (members _ hf).1
      have pb := positive b (members _ hf).2
      have logCross {a b c d : ℕ} (p : 0 < a) (q : 0 < b) (r : 0 < c) (s : 0 < d)
          (e : a*d = b*c) : log a-log c = log b-log d := by
        have z := congrArg (fun n : ℕ => log (n:ℝ)) e
        simp only [Nat.cast_mul,Real.log_mul (by positivity : (a:ℝ) ≠ 0) (by positivity : (d:ℝ) ≠ 0),
          Real.log_mul (by positivity : (b:ℝ) ≠ 0) (by positivity : (c:ℝ) ≠ 0)] at z
        linarith only [z]
      have coord (r : Shape) (h : Positive r) :
          0 < vertical r ∧ 0 < horizontal r ∧ 0 < siteProd r := by
        rcases r with ⟨a,b,c,d,u,v⟩
        obtain ⟨i,j,k,l,p,q⟩ := h
        exact ⟨q,p,by simp only [siteProd]; positivity⟩
      have branch (p q : Shape) (pi : Positive p) (qi : Positive q)
          (h : sameBranch (add a b) p (add x y) q = true) :
          cost R (add a b)-cost R p = cost R (add x y)-cost R q := by
        simp only [sameBranch,Bool.and_eq_true,decide_eq_true_eq] at h
        obtain ⟨a1,a2,a3⟩ := coord _ (plus pa pb)
        obtain ⟨b1,b2,b3⟩ := coord _ (plus px py)
        obtain ⟨c1,c2,c3⟩ := coord _ pi
        obtain ⟨d1,d2,d3⟩ := coord _ qi
        unfold cost
        linarith only [congrArg ((√(1+R^2)-1)*·) (logCross a1 b1 c1 d1 h.1.1),
          congrArg ((√(1+R^2)-R)*·) (logCross a2 b2 c2 d2 h.1.2),
          congrArg ((1+R-√(1+R^2))/2*·) (logCross a3 b3 c3 d3 h.2)]
      have lower (c a b : ℝ) : c-max a b = min (c-a) (c-b) := by
        rcases le_total a b with le|le
        · rw [max_eq_right le,min_eq_right (sub_le_sub_left le _)]
        rw [max_eq_left le,min_eq_left (sub_le_sub_left le _)]
      simp only [related,Bool.and_eq_true,Bool.or_eq_true] at eq
      change cost R (add x y)-max (cost R x) (cost R y) =
        cost R (add a b)-max (cost R a) (cost R b)
      rw [lower,lower]
      rcases eq with ⟨u,v⟩|⟨u,v⟩
      · rw [branch a x pa px u,branch b y pb py v]
      rw [branch a y pa py u,branch b x pb px v,min_comm]
    refine ⟨tied,?_⟩
    by_cases rep : (finalists.any fun F => related F (x,y)) = true
    · obtain ⟨F,hf,e⟩ := List.any_eq_true.mp rep
      exact ⟨F,hf,Or.inl e⟩
    suffices ∃ F ∈ finalists, gap R (x,y) < gap R F by
      obtain ⟨F,hf,e⟩ := this
      exact ⟨F,hf,.inr e⟩
    have use (l r : Node) (hl : 0 < l.2) (hr : 0 < r.2) (sep : atNode l < atNode r)
        (left : atNode l < t) (right : t ≤ atNode r) (h : covered l r (x,y) = true) :
        ∃ F ∈ finalists, gap R (x,y) < gap R F := by
      obtain ⟨⟨a,b⟩,mem,h⟩ := List.any_eq_true.mp h
      obtain ⟨i,j⟩ := members _ mem
      have pa := positive a i
      have pb := positive b j
      have cmp (d : Shape) (pd : Positive d)
          (e : curve l r (add a b) d (add x y) x = true ∨ curve l r (add a b) d (add x y) y = true) :
          cost R (add x y) - max (cost R x) (cost R y) < cost R (add a b) - cost R d := by
        have f := compare l r hl hr sep left right (add a b) d (add x y)
        rcases e with ex|ey
        · exact (sub_le_sub_left (le_max_left _ _) _).trans_lt (f x (plus pa pb) pd (plus px py) px ex)
        exact (sub_le_sub_left (le_max_right _ _) _).trans_lt (f y (plus pa pb) pd (plus px py) py ey)
      simp only [wins,Bool.and_eq_true,Bool.or_eq_true] at h
      refine ⟨(a,b),mem,?_⟩
      change _ < cost R (add a b) - max (cost R a) (cost R b)
      rcases le_total (cost R a) (cost R b) with k|k
      · rw [max_eq_right k]
        exact cmp _ pb h.2
      rw [max_eq_left k]
      exact cmp _ pa h.1
    have h := List.all_eq_true.mp (List.all_eq_true.mp table x hx) y hy
    have l : atNode zero < t := atZero.le.trans_lt t0
    have r : t ≤ atNode top := t1.trans_eq atTop.symm
    have grid (a : Node) (p : 0 < a.2) (q : atNode zero < atNode a) (z : atNode a < atNode top)
        (k : covered zero a (x,y) = true ∧ covered a top (x,y) = true) :
        ∃ F ∈ finalists, gap R (x,y) < gap R F := by
      rcases le_or_gt t (atNode a) with left|right
      · exact use _ _ (by decide : 0 < zero.2) p q l left k.1
      exact use _ _ p (by decide : 0 < top.2) z right r k.2
    change audit (x,y) = true at h
    simp only [audit,Bool.or_eq_true,Bool.and_eq_true] at h
    rcases h with (((a|a)|a)|a)|a
    · exact (rep a).elim
    · exact use zero top (by decide) (by decide) (by rw [atZero,atTop]; norm_num) l r a
    · exact grid one (by decide) (by norm_num [atNode,zero,one]) (by norm_num [atNode,one,top]) a
    · exact grid twoThirds (by decide) (by norm_num [atNode,zero,twoThirds])
        (by norm_num [atNode,twoThirds,top]) a
    rcases le_or_gt t (atNode fiveSixths) with u|u
    · exact use zero fiveSixths (by decide) (by decide) (by norm_num [atNode,zero,fiveSixths]) l u a.1.1
    rcases le_or_gt t (atNode tenNinths) with v|v
    · exact use fiveSixths tenNinths (by decide) (by decide) (by norm_num [atNode,fiveSixths,tenNinths]) u v a.1.2
    exact use tenNinths top (by decide) (by decide) (by norm_num [atNode,tenNinths,top]) v r a.2

end Proof.Binary.Diagram.Envelope
