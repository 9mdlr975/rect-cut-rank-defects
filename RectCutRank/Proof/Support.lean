import RectCutRank.Proof.Edges
import RectCutRank.Proof.Ranks
import RectCutRank.Proof.IntegerWinner

namespace Proof.Square

open Spec Real Ranks

def Bit (L a : ℝ) := a = 0 ∨ a = L

def Corner (L a b c d u v : ℝ) :=
  (a = L ∨ b = L ∨ c = L ∨ d = L) ∧ Bit L a ∧ Bit L b ∧ Bit L c ∧ Bit L d ∧ (u=0 ∨ v=0)

def Plane (L a b c d u v : ℝ) :=
  Sharp (Corner L a b c d u v)
    (squareEta L*(exp a+exp b+exp c+exp d)+2*(exp u+exp v))
    (4*squareD L*exp ((squareSiteWeight*(a+b+c+d)+squareBandWeight*(u+v))/2))

-- One site is already at the local maximum l. A linear objective
-- on the other three sites only needs the seven nonzero box corners.
private theorem binary (p q r l a b c : ℝ) (xp : 0 ≤ a) (yp : 0 ≤ b) (zp : 0 ≤ c)
    (ax : a ≤ l) (by' : b ≤ l) (cz : c ≤ l) (many : l ≤ a+b+c) :
    ∃ i j k : ℝ, (i=0 ∨ i=1) ∧ (j=0 ∨ j=1) ∧ (k=0 ∨ k=1) ∧ 1 ≤ i+j+k ∧
    p*a+q*b+r*c ≤ (p*i+q*j+r*k)*l := by
  let m := max (max p q) r
  by_cases n : m ≤ 0
  · have step : p*a+q*b+r*c ≤ m*l :=
      (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_right (show p ≤ m from (le_max_left _ _).trans (le_max_left _ _)) xp)
        (mul_le_mul_of_nonneg_right (show q ≤ m from (le_max_right _ _).trans (le_max_left _ _)) yp))
        (mul_le_mul_of_nonneg_right (show r ≤ m from le_max_right _ _) zp)).trans (by
          rw [← mul_add,← mul_add]
          exact mul_le_mul_of_nonpos_left many n)
    rcases le_total (max p q) r with h|h
    · exact ⟨0,0,1,Or.inl rfl,Or.inl rfl,Or.inr rfl,by norm_num,
        by simpa [m,max_eq_right h] using step⟩
    unfold m at step
    rw [max_eq_left h] at step
    rcases le_total p q with e|e
    · exact ⟨0,1,0,Or.inl rfl,Or.inr rfl,Or.inl rfl,by norm_num,
        by simpa [max_eq_right e] using step⟩
    exact ⟨1,0,0,Or.inr rfl,Or.inl rfl,Or.inl rfl,by norm_num,
      by simpa [max_eq_left e] using step⟩
  let use := fun x : ℝ => if 0 < x then (1:ℝ) else 0
  have bit (x : ℝ) : use x = 0 ∨ use x = 1 := by unfold use; split <;> simp
  have part (x y : ℝ) (a : 0 ≤ y) (b : y ≤ l) : x*y ≤ x*use x*l := by
    unfold use
    split
    · next h => simpa using mul_le_mul_of_nonneg_left b h.le
    · next h => simpa using mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) a
  refine ⟨use p,use q,use r,bit p,bit q,bit r,?_,?_⟩
  · unfold m at n
    rw [max_le_iff,max_le_iff] at n
    unfold use
    split_ifs <;> norm_num
    exact (n ⟨⟨le_of_not_gt (by assumption),le_of_not_gt (by assumption)⟩,le_of_not_gt (by assumption)⟩).elim
  linarith only [part p a xp ax,part q b yp by',part r c zp cz]
-- Once the total S of the sites is fixed, both bands lie in [0,S/2]
-- and their sum is at least l. These are the five possible linear supports.
private theorem polar {L : ℝ} {G : Prop} (l a b c u v A B C E P Q T : ℝ)
    (hp : 0 ≤ l) (cap : l ≤ L) (x : 0 ≤ a) (y : 0 ≤ b) (z : 0 ≤ c)
    (ax : a ≤ l) (by' : b ≤ l) (cz : c ≤ l) (many : l ≤ a+b+c)
    (pu : 0 ≤ u) (pv : 0 ≤ v) (hu : 2*u ≤ l+a+b+c) (hv : 2*v ≤ l+a+b+c) (uv : l ≤ u+v)
    (zero : Sharp G 0 T)
    (check : ∀ i j k m n w : ℝ, (i=0 ∨ i=1) → (j=0 ∨ j=1) → (k=0 ∨ k=1) →
      m = 1+i+j+k → (m=2 ∨ m=3 ∨ m=4) →
      ((n=1 ∧ w=0) ∨ (n=0 ∧ w=1) ∨ (n=m/2 ∧ w=0) ∨ (n=0 ∧ w=m/2) ∨
        (n=m/2 ∧ w=m/2)) →
      Sharp G ((A+B*i+C*j+E*k+P*n+Q*w)*L) T) :
    Sharp G (A*l+B*a+C*b+E*c+P*u+Q*v) T := by
  have select (f g : ℝ) (h : P*u+Q*v ≤ f*(l+a+b+c)+g*l)
      (available : ∀ m : ℝ, ∃ n w,
        ((n=1 ∧ w=0) ∨ (n=0 ∧ w=1) ∨ (n=m/2 ∧ w=0) ∨ (n=0 ∧ w=m/2) ∨
          (n=m/2 ∧ w=m/2)) ∧ f*m+g=P*n+Q*w) :
      Sharp G (A*l+B*a+C*b+E*c+P*u+Q*v) T := by
    obtain ⟨i,j,k,p,q,r,lo,e⟩ := binary (B+f) (C+f) (E+f) l a b c x y z ax by' cz many
    let m := 1+i+j+k
    have mh : m=2 ∨ m=3 ∨ m=4 := by
      unfold m
      rcases p with rfl|rfl <;> rcases q with rfl|rfl <;> rcases r with rfl|rfl <;>
        (norm_num <;> linarith only [lo])
    obtain ⟨n,w,possible,eq⟩ := available m
    have bound := check i j k m n w p q r rfl mh possible
    have price : Sharp G ((A+B*i+C*j+E*k+P*n+Q*w)*l) T := by
      rcases le_total 0 (A+B*i+C*j+E*k+P*n+Q*w) with pos|neg
      · exact bound.left (mul_le_mul_of_nonneg_left cap pos)
      exact zero.left (mul_nonpos_of_nonpos_of_nonneg neg hp)
    unfold m at eq
    exact price.left (by linarith only [h,e,congrArg (· * l) eq])
  rcases le_total 0 P with p|p <;> rcases le_total 0 Q with q|q
  · refine select ((P+Q)/2) 0 (by linarith only [mul_le_mul_of_nonneg_left hu p,mul_le_mul_of_nonneg_left hv q]) ?_
    exact fun m => ⟨m/2,m/2,Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))),by ring⟩
  · refine select (P/2) 0 (by linarith only [mul_le_mul_of_nonneg_left hu p,mul_nonpos_of_nonpos_of_nonneg q pv]) ?_
    exact fun m => ⟨m/2,0,Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)),by ring⟩
  · refine select (Q/2) 0 (by linarith only [mul_nonpos_of_nonpos_of_nonneg p pu,mul_le_mul_of_nonneg_left hv q]) ?_
    exact fun m => ⟨0,m/2,Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))),by ring⟩
  rcases le_total P Q with ge|ge
  · refine select 0 Q (by linarith only [mul_le_mul_of_nonneg_right ge pu,mul_le_mul_of_nonpos_left uv q]) ?_
    exact fun _ => ⟨0,1,Or.inr (Or.inl ⟨rfl,rfl⟩),by ring⟩
  refine select 0 P (by linarith only [mul_le_mul_of_nonneg_right ge pv,mul_le_mul_of_nonpos_left uv p]) ?_
  exact fun _ => ⟨1,0,Or.inl ⟨rfl,rfl⟩,by ring⟩

/- At equality every coordinate must have the same displacement from a
   supporting vertex. A saturated site and a zero band force displacement zero. -/
private theorem anchor {L : ℝ} (large : 6 ≤ exp L) (l a b c u v : ℝ) (h0 : 0 ≤ l) (cap : l ≤ L)
      (x : 0 ≤ a) (y : 0 ≤ b) (z : 0 ≤ c)
      (ax : a ≤ l) (by' : b ≤ l) (cz : c ≤ l) (many : l ≤ a+b+c)
      (pu : 0 ≤ u) (pv : 0 ≤ v) (hu : 2*u ≤ l+a+b+c) (hv : 2*v ≤ l+a+b+c) (uv : l ≤ u+v) :
      Plane L l a b c u v := by
  have zp : 0 < squareZ L := Real.exp_pos _
  have hp : 0 < squareEta L := by unfold squareEta; positivity
  have edges := edges L large
  let h := (squareSiteWeight*(l+a+b+c)+squareBandWeight*(u+v))/2
  let value := fun a b c d u v g : ℝ =>
    squareEta L*exp (a-g)+squareEta L*exp (b-g)+squareEta L*exp (c-g)+squareEta L*exp (d-g)+
    2*exp (u-g)+2*exp (v-g)
  have back (a b c d u v g : ℝ) :
      value a b c d u v g * exp g =
      squareEta L*(exp a+exp b+exp c+exp d)+2*(exp u+exp v) := by
    simp only [value,add_mul,mul_assoc,← Real.exp_add,sub_add_cancel]
    ring
  let W := value l a b c u v h
  let A := squareEta L*exp (l-h) - squareSiteWeight*W/2
  let B := squareEta L*exp (a-h) - squareSiteWeight*W/2
  let C := squareEta L*exp (b-h) - squareSiteWeight*W/2
  let E := squareEta L*exp (c-h) - squareSiteWeight*W/2
  let P := 2*exp (u-h) - squareBandWeight*W/2
  let Q := 2*exp (v-h) - squareBandWeight*W/2
  let T := A*l+B*a+C*b+E*c+P*u+Q*v + (4*squareD L-W)
  have touch (i j k n p q : ℝ) (ok : Plane L i j k n p q)
      (first : Corner L i j k n p q → i=L) :
      Sharp (Corner L l a b c u v) (A*i+B*j+C*k+E*n+P*p+Q*q) T := by
    let g := (squareSiteWeight*(i+j+k+n)+squareBandWeight*(p+q))/2
    have major : Sharp (Corner L i j k n p q) (value i j k n p q g) (4*squareD L) := by
      unfold Plane at ok
      rw [← back _ _ _ _ _ _ g] at ok
      exact ⟨le_of_mul_le_mul_right ok.1 (Real.exp_pos g),
        fun e => ok.2 (mul_le_mul_of_nonneg_right e (Real.exp_pos _).le)⟩
    have lower (w x y : ℝ) (pos : 0 < w) :
        Sharp (y-x+h-g=0) (w*exp (x-h)*(y-x+h-g+1)) (w*exp (y-g)) := by
      have lin : Sharp (y-x+h-g=0) (y-x+h-g+1) (exp (y-x+h-g)) :=
        ⟨Real.add_one_le_exp _,fun e => by
          by_contra ne
          exact (Real.add_one_lt_exp ne).not_ge e⟩
      have r := lin.mul (mul_pos pos (Real.exp_pos (x-h)))
      rw [mul_assoc w _ (exp _), ← Real.exp_add,show x-h+(y-x+h-g)=y-g by ring] at r
      exact r
    have all := (((((lower _ l i hp).add (lower _ a j hp)).add (lower _ b k hp)).add
      (lower _ c n hp)).add (lower 2 u p (by norm_num))).add (lower 2 v q (by norm_num))
    have eq : W = squareEta L*exp (l-h)+squareEta L*exp (a-h)+squareEta L*exp (b-h)+squareEta L*exp (c-h)+
        2*exp (u-h)+2*exp (v-h) := rfl
    have e : W*(g-h) = W*((squareSiteWeight*(i+j+k+n)+squareBandWeight*(p+q))/2-(squareSiteWeight*(l+a+b+c)+squareBandWeight*(u+v))/2) := rfl
    have id := congrArg (· * (h-g+1)) eq
    unfold value at major
    constructor
    · unfold T A B C E P Q
      linarith only [all.1,major.1,e,id]
    intro rev
    unfold T A B C E P Q at rev
    have corn := major.2 (by linarith only [all.1,rev,e,id])
    obtain ⟨⟨⟨⟨⟨ei,ej⟩,ek⟩,en⟩,ep⟩,eq'⟩ := all.2 (by linarith only [major.1,rev,e,id])
    have shift : h=g := by
      rcases corn.2.2.2.2.2 with hq|hq <;> linarith only [ei,first corn,cap,hq,ep,eq',pu,pv]
    rwa [show l=i by linarith only [ei,shift],show a=j by linarith only [ej,shift],
      show b=k by linarith only [ek,shift],show c=n by linarith only [en,shift],
      show u=p by linarith only [ep,shift],show v=q by linarith only [eq',shift]]
  have origin : Plane L 0 0 0 0 0 0 := by
    have q : 1 < squareM L := by
      unfold squareM
      linarith only [large,one_div_pos.mpr (Real.exp_pos L)]
    apply Sharp.strict
    simp only [squareD,add_zero,mul_zero,zero_div,Real.exp_zero]
    linarith only [q]
  have zero := touch _ _ _ _ _ _ origin (fun r => by
    rcases r.1 with h|h|h|h <;> exact h)
  simp only [mul_zero,add_zero] at zero
  have vertex (i j k m n w : ℝ) (pi : i=0 ∨ i=1) (pj : j=0 ∨ j=1) (pk : k=0 ∨ k=1)
      (mo : m=1+i+j+k) (mh : m=2 ∨ m=3 ∨ m=4)
      (bands : (n=1 ∧ w=0) ∨ (n=0 ∧ w=1) ∨ (n=m/2 ∧ w=0) ∨ (n=0 ∧ w=m/2) ∨
        (n=m/2 ∧ w=m/2)) : Sharp (Corner L l a b c u v) ((A+B*i+C*j+E*k+P*n+Q*w)*L) T := by
    have bit (i : ℝ) (p : i=0 ∨ i=1) : exp (i*L) = i*exp L+(1-i) := by
      rcases p with rfl|rfl <;> simp
    have sum : L+i*L+j*L+k*L = m*L := by rw [mo]; ring
    have value : exp L+exp (i*L)+exp (j*L)+exp (k*L) = m*exp L+(4-m) := by
      rw [bit _ pi,bit _ pj,bit _ pk,mo]
      ring
    have ok : Plane L L (i*L) (j*L) (k*L) (n*L) (w*L) := by
      have b (x : ℝ) (h : x=0 ∨ x=1) : Bit L (x*L) := by
        rcases h with rfl|rfl <;> simp [Bit]
      unfold Plane
      refine Sharp.map (P := n*L=0 ∨ w*L=0) ?_ (fun h =>
        ⟨.inl rfl,.inr rfl,b _ pi,b _ pj,b _ pk,h⟩)
      rw [sum,value]
      have low := edges m L 0 mh (.inl ⟨rfl,rfl⟩)
      have up := edges m (m*L/2) 0 mh (.inr (.inl ⟨rfl,rfl⟩))
      have both := edges m (m*L/2) (m*L/2) mh (.inr (.inr ⟨rfl,rfl⟩))
      rcases bands with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        simp only [one_mul,zero_mul,show m/2*L=m*L/2 by ring]
      · exact low.map (fun _ => .inr trivial)
      · rw [add_comm (exp 0),add_comm 0,or_comm]; exact low.map (fun _ => .inr trivial)
      · exact up.map (fun _ => .inr trivial)
      · rw [add_comm (exp 0),add_comm 0,or_comm]; exact up.map (fun _ => .inr trivial)
      exact both
    exact (touch _ _ _ _ _ _ ok (fun _ => rfl)).left (le_of_eq (by ring))
  have high := polar l a b c u v A B C E P Q T h0 cap x y z ax by' cz many pu pv hu hv uv zero vertex
  unfold T at high
  have best : Sharp (Corner L l a b c u v) W (4*squareD L) :=
    ⟨by linarith only [high.1],fun h => high.2 (by linarith only [h])⟩
  rw [Plane,← back _ _ _ _ _ _ h]
  exact best.scale (Real.exp_pos h)

theorem support {K : Type} [Field K] {d : ℕ} (hd : 6 ≤ d) {T : Array4 K} (ht : ValidArray d T) :
    let X := logProfile T
    Plane (log d) (X 0) (X 1) (X 2) (X 3) (X 4) (X 5) := by
  let X := logProfile T
  let L := log (d : ℝ)
  have large : 6 ≤ exp L := by
    unfold L
    rw [Real.exp_log (by positivity : 0 < (d:ℝ))]
    exact_mod_cast hd
  have anchor := anchor large
  have nn (i) : 0 ≤ X i := Real.log_nonneg (by exact_mod_cast rankPos ht i)
  have bounds : RectRealFaceRelaxation L X := by
    have eq : Aspect.logs (shapeOf (flatteningRanks T)) = X := by
      funext i
      fin_cases i <;> rfl
    exact eq ▸ (Aspect.pin.1 d _ (fits ht)).1
  obtain ⟨⟨⟨_,l⟩,⟨_,m⟩,⟨_,n⟩,⟨_,o⟩⟩,⟨aa,w⟩,⟨cc,w'⟩,⟨_,y⟩,⟨_,y'⟩⟩ := bounds
  obtain ⟨ba,ab⟩ := abs_le.mp aa
  obtain ⟨ec,ce⟩ := abs_le.mp cc
  have cross : ∀ i : Fin 4, flatteningRanks T (i.castLE (by decide)) ≤ flatteningRanks T 4 * flatteningRanks T 5 := by
    obtain ⟨A,B,C,D,a,b,c,e,U⟩ := T
    let _ : Fintype A := a
    let _ : Fintype B := b
    let _ : Fintype C := c
    let _ : Fintype D := e
    have w := crossing (turnArray U)
    have a := crossing (turnArray (turnArray U))
    have b := crossing (turnArray (turnArray (turnArray U)))
    rw [opposite U,Nat.mul_comm] at w
    rw [opposite U,opposite (turnArray U)] at a
    rw [opposite (turnArray U),opposite (turnArray (turnArray U)),opposite U,Nat.mul_comm] at b
    intro i
    fin_cases i
    · exact crossing U
    · exact w
    · exact a
    exact b
  have logCross (i : Fin 4) : X (i.castLE (by decide)) ≤ X 4 + X 5 := by
    apply Real.exp_le_exp.mp
    unfold X
    rw [Real.exp_add, expProfile ht, expProfile ht, expProfile ht]
    exact_mod_cast cross i
  have p : X 0 ≤ X 4 + X 5 := logCross 0
  have q : X 1 ≤ X 4 + X 5 := logCross 1
  have r : X 2 ≤ X 4 + X 5 := logCross 2
  have k : X 3 ≤ X 4 + X 5 := logCross 3
  have sumU : 2*X 4 ≤ X 0+X 1+X 2+X 3 := by linarith only [w,w']
  have sumV : 2*X 5 ≤ X 0+X 1+X 2+X 3 := by linarith only [y,y']
  have left : Plane L (X 0) (X 1) (X 2) (X 3) (X 4) (X 5) := by
    rcases le_total (max (X 2) (X 3)) (max (X 0) (X 1)) with h|h
    · rcases le_total (X 1) (X 0) with b|b
      · rw [max_eq_left b,max_le_iff] at h
        exact anchor _ _ _ _ _ _ (nn 0) l (nn 1) (nn 2) (nn 3) b h.1 h.2
          (by linarith only [ab,w']) (nn 4) (nn 5) sumU sumV p
      rw [max_eq_right b,max_le_iff] at h
      have f := anchor _ _ _ _ _ _ (nn 1) m (nn 0) (nn 2) (nn 3) b h.1 h.2
        (by linarith only [ba,w']) (nn 4) (nn 5) (by simpa only [add_assoc,add_comm,add_left_comm] using sumU)
        (by simpa only [add_assoc,add_comm,add_left_comm] using sumV) q
      simpa only [Plane,Corner,and_assoc,and_left_comm,and_comm,or_assoc,or_left_comm,or_comm,add_assoc,add_comm,add_left_comm] using f
    rcases le_total (X 3) (X 2) with b|b
    · rw [max_eq_left b,max_le_iff] at h
      have f := anchor _ _ _ _ _ _ (nn 2) n (nn 0) (nn 1) (nn 3) h.1 h.2 b
        (by linarith only [ce,w]) (nn 4) (nn 5) (by simpa only [add_assoc,add_comm,add_left_comm] using sumU)
        (by simpa only [add_assoc,add_comm,add_left_comm] using sumV) r
      simpa only [Plane,Corner,and_assoc,and_left_comm,and_comm,or_assoc,or_left_comm,or_comm,add_assoc,add_comm,add_left_comm] using f
    rw [max_eq_right b,max_le_iff] at h
    have f := anchor _ _ _ _ _ _ (nn 3) o (nn 0) (nn 1) (nn 2) h.1 h.2 b
      (by linarith only [ec,w]) (nn 4) (nn 5) (by simpa only [add_assoc,add_comm,add_left_comm] using sumU)
      (by simpa only [add_assoc,add_comm,add_left_comm] using sumV) k
    simpa only [Plane,Corner,and_assoc,and_left_comm,and_comm,or_assoc,or_left_comm,or_comm,add_assoc,add_comm,add_left_comm] using f
  exact left

end Proof.Square
