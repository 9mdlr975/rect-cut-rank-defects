import RectCutRank.Proof.Uniform.Grid2
import RectCutRank.Proof.Uniform.Grid3
import RectCutRank.Proof.Uniform.Grid4
import RectCutRank.Proof.Uniform.Grid5

namespace Proof.Uniform

open Real Set
open Proof.Aspect (Shape Fits Bounds)

theorem support (d : ℕ) (small : 2 ≤ d) (large : d ≤ 5) :
    (∀ x, x=P d ∨ x=Q d → price x = 2*log d ∧ rate x = d ∧ bill d x = 2*d) ∧
    (∀ x, Fits d x → ¬(x=P d ∨ x=Q d) → bill d x < 2*rate x) := by
  have dp : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  have mp : 0 < radius d := by unfold radius; positivity
  have tl : 41/99 ≤ t := by
    unfold t
    linarith only [(Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 140/99)).mpr (by norm_num : (140/99:ℝ)^2 < 2)]
  have tu : t ≤ 29/70 := by
    unfold t
    linarith only [(Real.sqrt_lt (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (0:ℝ) ≤ 99/70)).mpr
      (by norm_num)]
  have law : 2*s+t = 1 := by unfold s; ring
  have sp : 0 < s := by linarith only [tu,law]
  have tp : 0 < t := by linarith only [tl]
  have cert : (grid d && edges d) = true := by
    rcases (show d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 by omega) with rfl|rfl|rfl|rfl
    · exact grid2
    · exact grid3
    · exact grid4
    exact grid5
  simp only [Bool.and_eq_true] at cert
  obtain ⟨allGrid,allEdges⟩ := cert
  have base (x : Shape) (ax : 0 < A x) (bx : 0 < B x) (sx : 0 < S x)
      (ok : test d x = true) : bill d x < 2*rate x := by
    have ap : 0 < (A x:ℝ) := Nat.cast_pos.mpr ax
    have bp : 0 < (B x:ℝ) := Nat.cast_pos.mpr bx
    have np : 0 < (num d x:ℝ) := Nat.cast_pos.mpr (by unfold num; positivity)
    have denp : 0 < (den d:ℝ) := Nat.cast_pos.mpr (by unfold den; positivity)
    have hi : bill d x ≤ 2*((num d x:ℝ)/den d) := by
      have first := mul_le_mul_of_nonneg_right (show s ≤ 29/99 by linarith only [tl,law])
        (Nat.cast_nonneg (α := ℝ) (S x))
      have second := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right tu (Nat.cast_nonneg (α := ℝ) (U x))) mp.le
      refine (add_le_add first second).trans_eq ?_
      unfold num den radius
      push_cast
      field_simp
      ring
    refine hi.trans_lt (mul_lt_mul_of_pos_left ?_ (by norm_num))
    apply (Real.log_lt_log_iff (by positivity) (Real.exp_pos _)).mp
    rw [Real.log_exp,Real.log_div np.ne' denp.ne',price]
    have ct (n k l : ℕ) (h : num d x ^ n < den d ^ n * A x ^ k * B x ^ l) :
        n * (log (num d x) - log (den d)) < k * log (A x) + l * log (B x) := by
      have m := Real.log_lt_log (pow_pos np n)
        (show (num d x:ℝ)^n < (den d:ℝ)^n * A x^k * B x^l by exact_mod_cast h)
      rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
        Real.log_pow,Real.log_pow,Real.log_pow,Real.log_pow] at m
      linarith only [m]
    simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ok
    have i := ct 116 17 24 ok.1
    have j := ct 164 24 34 ok.2
    norm_num only [Nat.cast_ofNat] at i j
    unfold s
    rcases le_total (log (A x)) (2*log (B x)) with h|h
    · linarith only [i,mul_le_mul_of_nonneg_right (show 12/29 ≤ t by linarith only [tl])
        (sub_nonneg.mpr h)]
    linarith only [j,mul_le_mul_of_nonneg_right (show t ≤ 17/41 by linarith only [tu])
      (sub_nonneg.mpr h)]
  -- Convexity in a single log rank after dividing out its price.
  have segment (a b k u : ℝ) (ap : 0 ≤ a) (bp : 0 ≤ b)
      (l r x : ℝ) (lp : 0 < l) (lo : l ≤ x) (hi : x ≤ r)
      (e : a+b*l < 2*exp (u+k*log l)) (f : a+b*r < 2*exp (u+k*log r)) :
      a+b*x < 2*exp (u+k*log x) := by
    let g := fun z => a*exp (-k*z)+b*exp ((1-k)*z)
    have turn (y : ℝ) (py : 0 < y) :
        a+b*y < 2*exp (u+k*log y) ↔ g (log y) < 2*exp u := by
      rw [Real.exp_add,← mul_assoc,← div_lt_iff₀ (Real.exp_pos _)]
      have eq : g (log y) = (a+b*y)/exp (k*log y) := by
        unfold g
        rw [neg_mul,Real.exp_neg,sub_mul,one_mul,Real.exp_sub,Real.exp_log py]
        ring
      rw [eq]
    rw [turn x (lp.trans_le lo)]
    rw [turn l lp] at e
    rw [turn r (lp.trans_le (lo.trans hi))] at f
    have tangent (y z : ℝ) : exp z*(y-z+1) ≤ exp y := by
      refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add,add_sub_cancel]
    let z := log x
    have bound (v : ℝ) : g z + (b*exp ((1-k)*z)*(1-k) - a*exp (-k*z)*k)*(v-z) ≤ g v := by
      unfold g
      linarith only [mul_le_mul_of_nonneg_left (tangent (-k*v) (-k*z)) ap,
        mul_le_mul_of_nonneg_left (tangent ((1-k)*v) ((1-k)*z)) bp]
    rcases le_total (b*exp ((1-k)*z)*(1-k)) (a*exp (-k*z)*k) with h|h
    · have p := Real.log_le_log lp lo
      change _ ≤ z at p
      exact (le_trans (le_add_of_nonneg_right (mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr h) (sub_nonpos.mpr p))) (bound (log l))).trans_lt e
    have p := Real.log_le_log (lp.trans_le lo) hi
    change z ≤ _ at p
    exact (le_trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h)
      (sub_nonneg.mpr p))) (bound (log r))).trans_lt f
  have full (x : Shape) (p : x=P d ∨ x=Q d) :
      price x = 2*log d ∧ rate x = d ∧ bill d x = 2*d := by
    have e : A x = d^4 ∧ B x = d^2 ∧ S x = 4*d ∧ U x = d^2+1 := by
      rcases p with rfl|rfl <;> simp only [P,Q,A,B,S,U] <;> repeat' apply And.intro
      all_goals ring
    obtain ⟨a,b,c,u⟩ := e
    have h : price x = 2*log d := by
      rw [price,a,b,Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow]
      norm_num
      linarith only [congrArg (· * log (d:ℝ)) law]
    refine ⟨h,by rw [rate,h,mul_div_cancel_left₀ _ (by norm_num),Real.exp_log dp],?_⟩
    rw [bill,c,u]
    push_cast
    have eq : t*((d:ℝ)^2+1)/radius d = 2*d*t := by
      unfold radius
      field_simp
    rw [eq]
    linarith only [congrArg (· * (d:ℝ)) law]
  have strict (x : Shape) (hx : Fits d x) (bad : ¬(x=P d ∨ x=Q d)) :
      bill d x < 2*rate x := by
    have atAxis (l : ℕ) (p : ℕ → Bool) (ok : (List.range d).all p = true)
        (lp : 0 < l) (le : l ≤ d) : p (l-1) = true :=
      List.all_eq_true.mp ok _ (List.mem_range.mpr (by omega))
    have edge (i j : ℕ) (ip : 0 < i) (jp : 0 < j) (il : i ≤ d) (jl : j ≤ d)
        (ne : ¬(i=d ∧ j=d)) :
        bill d (i,i,j,j,1,i*j) < 2*rate (i,i,j,j,1,i*j) := by
      have e := atAxis i _ allEdges ip il
      have p := atAxis j _ e jp jl
      simp only [Nat.sub_add_cancel ip,Nat.sub_add_cancel jp,Bool.or_eq_true,decide_eq_true_eq] at p
      exact base _ (by simp only [A]; positivity) (by simp only [B]; positivity)
        (by simp only [S]; positivity) (p.resolve_left ne)
    rcases x with ⟨a,b,c,e,u,v⟩
    obtain ⟨pa,pb,pc,pe,da,db,dc,de,h,i,j,k,p,q⟩ := hx
    have up : 0 < u := Nat.pos_of_ne_zero fun z => by
      have t := h.1
      rw [z,mul_zero] at t
      exact pa.not_ge t
    have vp : 0 < v := Nat.pos_of_ne_zero fun z => by
      have t := j.1
      rw [z,mul_zero] at t
      exact pb.not_ge t
    have tie {a b : ℕ} (g : Bounds a b 1) : a=b := by
      obtain ⟨k,l,_⟩ := g
      simpa only [Nat.mul_one] using (le_antisymm (by simpa only [Nat.mul_one] using k : a ≤ b)
        (by simpa only [Nat.mul_one] using l))
    by_cases r : u=1
    · have eq := p r
      subst u
      subst v
      obtain rfl := tie h
      obtain rfl := tie i
      exact edge a c pa pc da dc (by rintro ⟨rfl,rfl⟩; exact bad (.inl rfl))
    by_cases z : v=1
    · have eq := q z
      subst v
      subst u
      have eq1 := tie j
      have eq2 := tie k
      subst c
      subst e
      have w := edge b a pb pa db da (by rintro ⟨rfl,rfl⟩; exact bad (.inr rfl))
      have ex : A (a,b,b,a,b*a,1) = A (b,b,a,a,1,b*a) := by simp only [A]; ring
      have es : S (a,b,b,a,b*a,1) = S (b,b,a,a,1,b*a) := by simp only [S]; ring
      unfold bill rate price
      rw [ex,es,show B (a,b,b,a,b*a,1) = B (b,b,a,a,1,b*a) by simp [B],
        show U (a,b,b,a,b*a,1) = U (b,b,a,a,1,b*a) by simp [U,add_comm]]
      exact w
    let P₀ := min (a*b) (c*e)
    let Q₀ := min (b*c) (e*a)
    have l : 2 ≤ u := by omega
    have g : 2 ≤ v := by omega
    have h1 : u ≤ P₀ := le_min h.2.2 i.2.2
    have h2 : v ≤ Q₀ := le_min j.2.2 k.2.2
    have cert4 := atAxis e _ (atAxis c _ (atAxis b _ (atAxis a _ allGrid pa da) pb db) pc dc) pe de
    simp only [Nat.sub_add_cancel pa,Nat.sub_add_cancel pb,Nat.sub_add_cancel pc,
      Nat.sub_add_cancel pe] at cert4
    change boundary d a b c e = true at cert4
    dsimp only [boundary] at cert4
    rw [ite_eq_left (show 2 ≤ P₀ ∧ 2 ≤ Q₀ from ⟨l.trans h1,g.trans h2⟩)] at cert4
    simp only [Bool.and_eq_true] at cert4
    let W := fun r q : ℕ => bill d (a,b,c,e,r,q) < 2*rate (a,b,c,e,r,q)
    have corner (r q : ℕ) (rp : 0 < r) (qp : 0 < q) (k : test d (a,b,c,e,r,q) = true) :
        W r q := base _ (by simp only [A]; positivity) (by simp only [B]; positivity)
      (by simp only [S]; positivity) k
    have form (r q : ℕ) (rp : 0 < r) (qp : 0 < q) :
        W r q ↔ s*↑(a+b+c+e:ℕ) + t*((r:ℝ)+q)/radius d <
          2*exp (s*log ((a*b*c*e:ℕ):ℝ)/2+t/2*(log r + log q)) := by
      simp only [W,bill,rate,price,S,A,B,U,Nat.cast_add,Nat.cast_mul]
      rw [Real.log_mul (by positivity : (r:ℝ) ≠ 0) (by positivity : (q:ℝ) ≠ 0)]
      ring_nf
    have swap (r q : ℕ) : W r q ↔ W q r := by
      simp only [W,bill,rate,price,S,A,B,U]
      rw [Nat.add_comm r q,Nat.mul_comm r q]
    have spread (q n m : ℕ) (qp : 0 < q) (low : 2 ≤ m) (high : m ≤ n)
        (b0 : W 2 q) (b1 : W n q) : W m q := by
      let C := s*↑(a+b+c+e:ℕ)+t*q/radius d
      let E := s*log ((a*b*c*e:ℕ):ℝ)/2+t/2*log q
      have rep (r : ℕ) (rp : 0 < r) :
          W r q ↔ C+(t/radius d)*r < 2*exp (E+t/2*log r) := by
        rw [form _ _ rp qp]
        unfold C E
        ring_nf
      have cp : 0 ≤ C := by unfold C; positivity
      rw [rep _ (by omega)]
      exact segment C _ (t/2) E cp (by positivity) _ _ _ (by norm_num : (0:ℝ) < ↑(2:ℕ))
        (Nat.cast_le.mpr low) (Nat.cast_le.mpr high)
        ((rep _ (by norm_num)).mp b0) ((rep _ (by omega)).mp b1)
    have np : 0 < P₀ := up.trans_le h1
    have nq : 0 < Q₀ := vp.trans_le h2
    apply (swap u v).mpr
    exact spread u Q₀ v up g h2
      ((swap _ _).mpr (spread 2 P₀ u (by norm_num) l h1
        (corner 2 2 (by norm_num) (by norm_num) cert4.1.1.1)
        (corner _ 2 np (by norm_num) cert4.1.1.2)))
      ((swap _ _).mpr (spread Q₀ P₀ u nq l h1
        (corner 2 _ (by norm_num) nq cert4.1.2) (corner _ _ np nq cert4.2)))
  exact ⟨full,strict⟩

end Proof.Uniform
