import RectCutRank.Proof.Binary.Cells1
import RectCutRank.Proof.Binary.Cells2
import RectCutRank.Proof.Binary.Cells3

namespace Proof.Binary.Diagram.Switch

open Real Set
open Proof.Aspect (Shape)

theorem phases : ∀ w ∈ cells, Phase w := by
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
    rw [← pow_mul,← pow_mul,← pow_mul,← pow_mul,← pow_add,← pow_mul,← pow_mul]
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
  have interpolate (x : Shape) (l r t : ℝ) :
      (r-l)^2*quad t t x =
        (r-t)^2*quad l l x + 2*(r-t)*(t-l)*quad l r x + (t-l)^2*quad r r x := by
    unfold quad
    ring
  have order (l r : Node) (pl : 0 < l.2) (pr : 0 < r.2) (sep : atNode l < atNode r)
      (x y : Shape) (px : Positive x) (py : Positive y) (ok : base l r x y = true)
      (t : ℝ) (ht : t ∈ Icc (atNode l) (atNode r)) : quad t t y ≤ quad t t x := by
    have step (i j : Node) (p : 0 < i.2) (q : 0 < j.2) (le : price i j y ≤ price i j x) :
        quad (atNode i) (atNode j) y ≤ quad (atNode i) (atNode j) x := by
      have b := clear i j y py
      have h := Real.log_le_log b.1 (Nat.cast_le.mpr le)
      rw [b.2 p q,(clear i j x px).2 p q] at h
      exact le_of_mul_le_mul_left h (by positivity)
    simp only [base,Bool.and_eq_true,decide_eq_true_eq] at ok
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos (sub_pos.mpr sep))
    rw [interpolate y (atNode l) (atNode r) t,interpolate x (atNode l) (atNode r) t]
    exact add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (step l l pl pl ok.1.1) (sq_nonneg _))
      (mul_le_mul_of_nonneg_left (step l r pl pr ok.1.2)
        (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sub_nonneg.mpr ht.2)) (sub_nonneg.mpr ht.1))))
      (mul_le_mul_of_nonneg_left (step r r pr pr ok.2) (sq_nonneg _))
  have branch (l r : Node) (pl : 0 < l.2) (pr : 0 < r.2) (X x Y y : Shape)
      (pa : Positive X) (px : Positive x) (pb : Positive Y) (py : Positive y)
      (h : above l r X x Y y = true) (t : ℝ) (ht : t ∈ Icc (atNode l) (atNode r)) :
      quad t t Y - quad t t y < quad t t X - quad t t x := by
    let u := atNode l
    let v := atNode r
    have step (i j : Node) (pi : 0 < i.2) (pj : 0 < j.2) (h : compareAt i j X x Y y = true) :
        quad (atNode i) (atNode j) Y - quad (atNode i) (atNode j) y <
        quad (atNode i) (atNode j) X - quad (atNode i) (atNode j) x := by
      have ca := clear i j X pa
      have cb := clear i j Y pb
      have cx := clear i j x px
      have cy := clear i j y py
      have z := Real.log_lt_log (mul_pos cb.1 cx.1)
        (show (price i j Y:ℝ)*price i j x < (price i j X:ℝ)*price i j y by
          exact_mod_cast (of_decide_eq_true h : price i j Y*price i j x < price i j X*price i j y))
      rw [Real.log_mul cb.1.ne' cx.1.ne',Real.log_mul ca.1.ne' cy.1.ne',
        cb.2 pi pj,cx.2 pi pj,ca.2 pi pj,cy.2 pi pj] at z
      apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 2*(i.2:ℝ)*j.2)
      linarith only [z]
    simp only [above,Bool.and_eq_true] at h
    rcases ht.1.eq_or_lt with a|a
    · rw [← a]
      exact step _ _ pl pl h.1.1
    have o := mul_le_mul_of_nonneg_left (step l l pl pl h.1.1).le (sq_nonneg (v-t))
    have e := mul_le_mul_of_nonneg_left (step l r pl pr h.1.2).le
      (show 0 ≤ 2*(v-t)*(t-u) from mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr ht.2))
        (sub_nonneg.mpr a.le))
    have g := mul_lt_mul_of_pos_left (step r r pr pr h.2) (sq_pos_of_pos (sub_pos.mpr a))
    apply lt_of_mul_lt_mul_left _ (sq_nonneg (v-u))
    unfold u v at *
    linarith only [o,e,g,interpolate X (atNode l) (atNode r) t,interpolate x (atNode l) (atNode r) t,
      interpolate Y (atNode l) (atNode r) t,interpolate y (atNode l) (atNode r) t]
  have entries : ∀ F ∈ finalists, F.1 ∈ catalogue ∧ F.2 ∈ catalogue := by
    have u : (finalists.all fun f => decide (f.1 ∈ catalogue ∧ f.2 ∈ catalogue)) = true := by decide
    exact fun f h => of_decide_eq_true (List.all_eq_true.mp u f h)
  have beat (l r : Node) (pl : 0 < l.2) (pr : 0 < r.2)
      (X Y : Duel) (px : X ∈ finalists) (py : Y ∈ finalists) (good : beats l r X Y = true)
      (t : ℝ) (ht : t ∈ Icc (atNode l) (atNode r)) : value t Y < value t X := by
    have x := positive _ (entries _ px).1
    have x' := positive _ (entries _ px).2
    have y := positive _ (entries _ py).1
    have y' := positive _ (entries _ py).2
    have use (z : Shape) (pz : Positive z)
        (e : above l r (add X.1 X.2) z (add Y.1 Y.2) Y.1 = true ∨
          above l r (add X.1 X.2) z (add Y.1 Y.2) Y.2 = true) :
        value t Y < quad t t (add X.1 X.2) - quad t t z := by
      have f := branch l r pl pr (add X.1 X.2) z (add Y.1 Y.2)
      rcases e with i|i
      · exact (sub_le_sub_left (le_max_left _ _) _).trans_lt
          (f _ (plus x x') pz (plus y y') y i t ht)
      exact (sub_le_sub_left (le_max_right _ _) _).trans_lt
        (f _ (plus x x') pz (plus y y') y' i t ht)
    simp only [beats,Bool.and_eq_true,Bool.or_eq_true] at good
    unfold value
    rcases le_total (quad t t X.1) (quad t t X.2) with q|q
    · rw [max_eq_right q]; exact use _ x' good.2
    rw [max_eq_left q]; exact use _ x good.1
  have transition (u v : ℝ) (X Y : Duel) (uv : u < v)
      (h : value u Y < value u X) (k : value v X < value v Y)
      (A B C : ℝ) (eq : ∀ t ∈ Icc u v, value t Y-value t X = A + B*t + C*t^2) :
      ∃ τ ∈ Ioo u v, ∀ t ∈ Icc u v,
        (value t X = value t Y ↔ t = τ) ∧
        (value t X > value t Y ↔ t < τ) ∧
        (value t X < value t Y ↔ τ < t) := by
    let g := fun x : ℝ => A+B*x+C*x^2
    have gu : g u < 0 := (eq u ⟨le_rfl,uv.le⟩).symm.trans_lt (sub_neg.mpr h)
    have gv : 0 < g v := (sub_pos.mpr k).trans_eq (eq v ⟨uv.le,le_rfl⟩)
    have gc : Continuous g := by unfold g; fun_prop
    obtain ⟨τ,hτ,e⟩ := intermediate_value_Ioo uv.le gc.continuousOn ⟨gu,gv⟩
    let line := fun x : ℝ => B+C*(x+τ)
    have split (x : ℝ) : g x = (x-τ)*line x := by
      unfold line
      unfold g at e ⊢
      linarith only [e]
    rw [split] at gu gv
    have l : 0 < line u := by
      by_contra! n
      exact gu.not_ge (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hτ.1.le) n)
    have r : 0 < line v := pos_of_mul_pos_right gv (sub_nonneg.mpr hτ.2.le)
    refine ⟨τ,hτ,?_⟩
    intro x hx
    have p : 0 < line x := by
      rcases le_total 0 C with c|c
      · exact l.trans_le (add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (add_le_add hx.1 (le_refl τ)) c))
      exact r.trans_le (add_le_add le_rfl (mul_le_mul_of_nonpos_left
        (add_le_add hx.2 (le_refl τ)) c))
    have z : value x Y - value x X = (x-τ)*line x := (eq x hx).trans (split x)
    rcases lt_trichotomy x τ with a|a|a
    · have b := mul_neg_of_neg_of_pos (sub_neg.mpr a) p
      have t : value x Y < value x X := sub_neg.mp (z.trans_lt b)
      exact ⟨iff_of_false t.ne' a.ne,iff_of_true t a,iff_of_false t.not_gt a.not_gt⟩
    · have t : value x X = value x Y := by rw [show x-τ = 0 from sub_eq_zero.mpr a,zero_mul] at z; exact (sub_eq_zero.mp z).symm
      exact ⟨iff_of_true t a,iff_of_false t.le.not_gt a.ge.not_gt,iff_of_false t.ge.not_gt a.le.not_gt⟩
    · have t : value x X < value x Y := sub_pos.mp ((mul_pos (sub_pos.mpr a) p).trans_eq z.symm)
      exact ⟨iff_of_false t.ne a.ne',iff_of_false t.not_gt a.not_gt,iff_of_true t a⟩
  have audit : cells.all check = true := by
    rw [show cells = first ++ middle ++ last from rfl]
    simp only [List.all_append,check1,check2,check3,Bool.and_self]
  have eq (X Y : Duel) : same X Y = true ↔ X=Y := by
    simp only [same,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨fun e => Prod.ext e.1 e.2,fun e => e ▸ ⟨rfl,rfl⟩⟩
  rintro ⟨l,r,X,Y⟩ h
  have ok : check (l,r,X,Y) = true := List.all_eq_true.mp audit _ h
  simp only [check,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,eq] at ok
  obtain ⟨⟨⟨⟨pl,pr,bound⟩,mx,my⟩,ex⟩,s⟩ := ok
  have sep : atNode l < atNode r := by
    rw [atNode,atNode,div_lt_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast bound
  refine ⟨mx,my,sep,?_,?_⟩
  · intro t ht Z mz nx ny
    have z := List.all_eq_true.mp ex Z mz
    simp only [Bool.or_eq_true,eq] at z
    rcases z with ((i|i)|i)|i
    · exact (nx i).elim
    · exact (ny i).elim
    · exact (beat l r pl pr X Z mx mz i t ht).trans_le (le_max_left _ _)
    exact (beat l r pl pr Y Z my mz i t ht).trans_le (le_max_right _ _)
  rcases s with same|⟨⟨sx,sy⟩,left,right⟩
  · exact .inl same
  have fixed (D : Duel) (mem : D ∈ finalists) (st : stable l r D = true) :
      ∃ A B C : ℝ, ∀ t ∈ Icc (atNode l) (atNode r), value t D = A+B*t+C*t^2 := by
    let p := chosen l r D
    let q := add D.1 D.2
    have top (t : ℝ) (ht : t ∈ Icc (atNode l) (atNode r)) :
        max (quad t t D.1) (quad t t D.2) = quad t t p := by
      have i := positive _ (entries D mem).1
      have j := positive _ (entries D mem).2
      simp only [stable,Bool.or_eq_true] at st
      unfold p chosen
      split
      · next a => exact max_eq_left (order l r pl pr sep _ _ i j a t ht)
      · next a => exact max_eq_right (order l r pl pr sep _ _ j i (st.resolve_left a) t ht)
    refine ⟨2*log (vertical q)-2*log (vertical p),log (siteProd q)-log (siteProd p),
      log (horizontal q)-log (horizontal p),fun t ht => ?_⟩
    rw [value,top t ht]
    unfold q quad
    ring
  obtain ⟨A,B,C,x⟩ := fixed X mx sx
  obtain ⟨D,E,F,y⟩ := fixed Y my sy
  right
  refine transition _ _ X Y sep
    (beat _ _ pl pl X Y mx my left _ ⟨le_rfl,le_rfl⟩)
    (beat _ _ pr pr Y X my mx right _ ⟨le_rfl,le_rfl⟩) (D-A) (E-B) (F-C) ?_
  intro t ht
  rw [x _ ht,y _ ht]
  ring

end Proof.Binary.Diagram.Switch
