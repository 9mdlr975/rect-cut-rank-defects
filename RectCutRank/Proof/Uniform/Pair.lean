import RectCutRank.Proof.Stretch23.Sites
import RectCutRank.Proof.IntegerWinner
import RectCutRank.Proof.Profiles
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Two equally weighted square inputs

Orient the difference so the sum of the four site differences is nonnegative.
A common radius r bounds each absolute site difference and half their sum.
For site drift D the two band differences then lie in [r - 2L, 2L - r + D].
The centered score has no interior maximum in either band coordinate.
-/

namespace Proof.SquarePair

open Spec Real Aspect Cutoff

private def Room (a b c d r : ℝ) : Prop :=
  |a| ≤ r ∧ |b| ≤ r ∧ |c| ≤ r ∧ |d| ≤ r ∧ |a| + |b| + |c| + |d| ≤ 2*r

private theorem room_min {a b c d r t : ℝ} (h : Room a b c d r) (k : Room a b c d t) :
    Room a b c d (min r t) := by
  rcases le_total r t with l|l
  · rwa [min_eq_left l]
  rwa [min_eq_right l]

private theorem rotate {a b c d r : ℝ} (h : Room b c d a r) : Room a b c d r :=
  ⟨h.2.2.2.1,h.1,h.2.1,h.2.2.1,by linarith only [h.2.2.2.2]⟩

private theorem pair (a b : ℝ) : |a|+|b| = max (a+b) (max (-(a+b)) |a-b|) := by
  simp only [abs_eq_max_neg]
  grind

private theorem edge {a b c d u v L : ℝ} (ha : a ≤ L) (hb : b ≤ L)
    (hc : c ≤ L) (hd : d ≤ L) (x : Face a b u) (y : Face c d v) :
    -((a-c)+(b-d)) ≤ 2*L-(u-v) ∧ |(a-c)-(b-d)| ≤ 2*L-(u-v) := by
  obtain ⟨l,r⟩ := abs_le.mp y.1
  exact ⟨by linarith only [x.2,hc,hd,(abs_nonneg _).trans y.1],abs_le.mpr
    ⟨by linarith only [hb,x.2,r],by linarith only [ha,x.2,l]⟩⟩

/-- On each of the two disjoint edges the absolute changes sum to at most H,
unless both sites increase. The signed sum 2D bounds the joint excess. -/
private theorem axis {a b c d D H : ℝ} (pos : 0 ≤ D) (sum : a+b+c+d = 2*D)
    (ab : -(a+b) ≤ H ∧ |a-b| ≤ H) (cd : -(c+d) ≤ H ∧ |c-d| ≤ H) :
    Room a b c d (H+D) := by
  obtain ⟨l,r⟩ := abs_le.mp ab.2
  obtain ⟨s,t⟩ := abs_le.mp cd.2
  refine ⟨abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩,?_⟩
  all_goals try linarith only [sum,pos,l,r,s,t,ab.1,cd.1]
  rw [add_assoc (|a|+|b|),pair,pair c d]
  rcases le_total (a+b) H with h|h <;> rcases le_total (c+d) H with k|k
  · linarith only [max_le h (max_le ab.1 ab.2),max_le k (max_le cd.1 cd.2),pos]
  · rw [max_eq_left ((max_le cd.1 cd.2).trans k)]
    linarith only [max_le h (max_le ab.1 ab.2),sum,ab.1]
  · rw [max_eq_left ((max_le ab.1 ab.2).trans h)]
    linarith only [max_le k (max_le cd.1 cd.2),sum,cd.1]
  rw [max_eq_left ((max_le ab.1 ab.2).trans h),max_eq_left ((max_le cd.1 cd.2).trans k)]
  linarith only [sum,(abs_nonneg _).trans ab.2]

/-- In the reverse direction the signed sum rules out an excess on either edge. -/
private theorem reverseAxis {a b c d D H : ℝ} (pos : 0 ≤ D) (sum : a+b+c+d = 2*D)
    (ab : -(-a + -b) ≤ H ∧ |-a - -b| ≤ H) (cd : -(-c + -d) ≤ H ∧ |-c - -d| ≤ H) :
    Room a b c d H := by
  have left : |a|+|b| ≤ H := by
    rw [pair,abs_sub_comm,← neg_sub_neg a b]
    exact max_le (by linarith only [ab.1]) (max_le (by linarith only [cd.1,pos,sum]) ab.2)
  have right : |c|+|d| ≤ H := by
    rw [pair,abs_sub_comm,← neg_sub_neg c d]
    exact max_le (by linarith only [cd.1]) (max_le (by linarith only [ab.1,pos,sum]) cd.2)
  exact ⟨(le_add_of_nonneg_right (abs_nonneg b)).trans left,
    (le_add_of_nonneg_left (abs_nonneg a)).trans left,
    (le_add_of_nonneg_right (abs_nonneg d)).trans right,
    (le_add_of_nonneg_left (abs_nonneg c)).trans right,by linarith only [left,right]⟩

private theorem site_cost {a b c d r : ℝ} (room : Room a b c d r) :
    (lens a + lens b + lens c + lens d)/2 ≤ lens r := by
  have rp := (abs_nonneg _).trans room.1
  rcases rp.eq_or_lt with z|p
  · have zero {v : ℝ} (h : |v| ≤ r) : v = 0 := abs_nonpos_iff.mp (h.trans_eq z.symm)
    rw [zero room.1,zero room.2.1,zero room.2.2.1,zero room.2.2.2.1,← z,lens_zero]
    norm_num
  have line {v : ℝ} (h : |v| ≤ r) : r*lens v ≤ |v| * lens r := by
    simpa only [lens_abs] using slope (abs_nonneg _) h
  apply le_of_mul_le_mul_left _ p
  linarith only [line room.1,line room.2.1,line room.2.2.1,line room.2.2.2.1,
    mul_le_mul_of_nonneg_right room.2.2.2.2 (lens_nonneg r)]

/-- Intersect the two edge budgets in each direction. Reducing the result
to at most 2L is valid because every site difference has magnitude at most L. -/
private theorem geometry {L : ℝ} {x y : CutProfile}
    (ax : RectRealFaceRelaxation L x) (ay : RectRealFaceRelaxation L y)
    (pos : 0 ≤ drift x y) :
    ∃ r, drift x y ≤ r ∧ r ≤ 2*L ∧ moment x y ≤ lens r ∧
      x 4-y 4 ∈ Set.Icc (r-2*L) (2*L-r+drift x y) ∧
      x 5-y 5 ∈ Set.Icc (r-2*L) (2*L-r+drift x y) := by
  obtain ⟨⟨a,b,c,d⟩,ab,cd,bc,da⟩ := ax
  obtain ⟨⟨e,f,g,h⟩,ef,gh,fg,he⟩ := ay
  let D := drift x y
  let u := x 4-y 4
  let v := x 5-y 5
  let z (i : Fin 6) := x i-y i
  have s : z 0+z 1+z 2+z 3 = 2*D := by unfold z D drift total; ring
  have t : z 1+z 2+z 3+z 0 = 2*D := by linarith only [s]
  have up := axis pos s (edge a.2 b.2 e.2 f.2 ab ef) (edge c.2 d.2 g.2 h.2 cd gh)
  have vp := rotate (axis pos t (edge b.2 c.2 f.2 g.2 bc fg) (edge d.2 a.2 h.2 e.2 da he))
  have p := edge e.2 f.2 a.2 b.2 ef ab
  have q := edge g.2 h.2 c.2 d.2 gh cd
  have j := edge f.2 g.2 b.2 c.2 fg bc
  have k := edge h.2 e.2 d.2 a.2 he da
  have flip (i) : y i-x i = -z i := (neg_sub _ _).symm
  simp only [flip] at p q j k
  rw [sub_neg_eq_add] at p q j k
  have un := reverseAxis pos s p q
  have vn := rotate (reverseAxis pos t j k)
  let r := min (min (2*L-u+D) (2*L-v+D)) (min (2*L+u) (2*L+v))
  have room : Room (z 0) (z 1) (z 2) (z 3) r :=
    room_min (room_min up vp) (room_min un vn)
  have low : D ≤ r := by
    linarith only [s,room.2.2.2.2,le_abs_self (z 0),le_abs_self (z 1),
      le_abs_self (z 2),le_abs_self (z 3)]
  have ub : D ≤ 2*L := by
    unfold D drift total
    linarith only [a.2,b.2,c.2,d.2,e.1,f.1,g.1,h.1]
  obtain ⟨l,m⟩ := le_min_iff.mp (le_refl r)
  obtain ⟨l₁,l₂⟩ := le_min_iff.mp l
  obtain ⟨m₁,m₂⟩ := le_min_iff.mp m
  refine ⟨min r (2*L), le_min low ub, min_le_right _ _, ?_, ?_, ?_⟩
  · have bound {i} (hi : x i ∈ Set.Icc 0 L) (hj : y i ∈ Set.Icc 0 L) :
        |z i| ≤ L := abs_le.mpr ⟨by unfold z; linarith only [hi.1,hj.2],
          by unfold z; linarith only [hi.2,hj.1]⟩
    have big : Room (z 0) (z 1) (z 2) (z 3) (2*L) := by
      have lp := a.1.trans a.2
      unfold Room
      exact ⟨(bound a e).trans (by linarith only [lp]),(bound b f).trans (by linarith only [lp]),
        (bound c g).trans (by linarith only [lp]),(bound d h).trans (by linarith only [lp]),
        by linarith only [bound a e,bound b f,bound c g,bound d h]⟩
    exact site_cost (room_min room big)
  · change _ ≤ u ∧ u ≤ 2*L-min r (2*L)+D
    constructor <;> linarith only [min_le_left r (2*L),l₁,m₁]
  change _ ≤ v ∧ v ≤ 2*L-min r (2*L)+D
  constructor <;> linarith only [min_le_left r (2*L),l₂,m₂]

/-- At fixed sum, spreading two arguments increases their total lens cost. -/
private theorem spread {a b c d : ℝ} (l : a ≤ b) (h : b ≤ d) (e : a+d = b+c) :
    lens b + lens c ≤ lens a + lens d := by
  rcases (l.trans h).eq_or_lt with eq|lt
  · rw [show b = a by linarith,show c = d by linarith]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr lt)
  rw [show c = a+d-b by linarith only [e]]
  linarith only [chord l h,chord (show a ≤ a+d-b by linarith only [h])
    (show a+d-b ≤ d by linarith only [l])]

private theorem half (x : ℝ) : lens x ≤ 4*lens (x/2) := by
  have h : cosh (x/2) ≤ cosh (x/2/2)^4 := by
    have a := Real.cosh_two_mul (x/2/2)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at a
    linarith only [a,Real.cosh_sq_sub_sinh_sq (x/2/2),sq_nonneg (cosh (x/2/2)^2-1)]
  have e := Real.log_le_log (Real.cosh_pos _) h
  rw [Real.log_pow] at e
  norm_num at e
  exact e

open Spec renaming squareBandWeight → t

private theorem weights : 2/5 ≤ t ∧ t ≤ 1/2 := by
  unfold squareBandWeight
  constructor
  · linarith only [(Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 7/5)).mpr (by norm_num : (7/5:ℝ)^2 < 2)]
  linarith only [(Real.sqrt_lt (by norm_num : (0:ℝ) ≤ 2)
    (by norm_num : (0:ℝ) ≤ 3/2)).mpr (by norm_num)]

private theorem tp : 0 < t := by linarith only [weights.1]

/-- Moving a band away from the weighted mean can only increase the score. -/
private theorem move {u m z : ℝ} (hm : m ≤ u) (hz : u ≤ z) :
    2*(lens (m+t*(z-u)/2)-lens m) ≤ t*(lens z-lens u) := by
  rcases hz.eq_or_lt with eq|lt
  · rw [eq,sub_self,mul_zero,zero_div,add_zero,sub_self,sub_self,mul_zero,mul_zero]
  have p := sub_pos.mpr lt
  have a := chord (show m ≤ m+t*(z-u)/2 by linarith only [mul_pos tp p])
    (show m+t*(z-u)/2 ≤ m+(z-u) by
      linarith only [p,mul_le_mul_of_nonneg_right weights.2 p.le])
  have b := spread hm lt.le (show m+z = u+(m+(z-u)) by ring)
  apply le_of_mul_le_mul_left _ p
  linarith only [a,mul_le_mul_of_nonneg_left b (mul_pos tp p).le]

private noncomputable def score (D u v : ℝ) :=
  t*(lens u+lens v) - 2*lens (((1-t)*D+t*(u+v))/2)

private theorem endpoint {D a b u : ℝ} (v : ℝ) (hu : u ∈ Set.Icc a b) :
    score D u v ≤ score D a v ∨ score D u v ≤ score D b v := by
  let m := ((1-t)*D+t*(u+v))/2
  unfold score
  rcases le_total m u with h|h
  · right
    rw [show ((1-t)*D+t*(b+v))/2 = m+t*(b-u)/2 by unfold m; ring]
    linarith only [move h hu.2]
  left
  have e := move (neg_le_neg h) (neg_le_neg hu.1)
  rw [show -m+t*(-a - -u)/2 = -(((1-t)*D+t*(a+v))/2) by unfold m; ring,
    lens_neg,lens_neg,lens_neg,lens_neg] at e
  linarith only [e]

/-- Put M = 2L. The mixed corners have mean D/2. At the upper corner the
mean is at least 2D/3. In each case the loss covers (2/3) lens r, strictly
more than the site coefficient 1 - t can recover when r is positive. -/
private theorem corners {D r M : ℝ} (dp : 0 ≤ D) (dr : D ≤ r) (rm : r ≤ M) :
    ∀ u v, (u = r-M ∨ u = M-r+D) → (v = r-M ∨ v = M-r+D) →
      (2/3)*lens r + score D u v ≤ 2*t*lens M := by
  have rp := dp.trans dr
  have l := combine_sites rp (sub_nonneg.mpr rm) (show r+(M-r) ≤ M by linarith)
  have h := spread dr rm (show D+M = r+(M-r+D) by ring)
  have a := mul_le_mul_of_nonneg_left l tp.le
  have b := mul_le_mul_of_nonneg_left h tp.le
  have margin := mul_le_mul_of_nonneg_right weights.1 (lens_nonneg r)
  have mixed : (2/3)*lens r + score D (r-M) (M-r+D) ≤ 2*t*lens M := by
    rw [score,← lens_neg (r-M),neg_sub,
      show ((1-t)*D+t*(r-M+(M-r+D)))/2 = D/2 by ring]
    linarith only [a,b,half D,mul_le_mul_of_nonneg_right weights.2 (lens_nonneg D),
      margin,lens_nonneg r]
  rintro u v (rfl|rfl) (rfl|rfl)
  · rw [score,← lens_neg (r-M),neg_sub]
    linarith only [a,margin,lens_nonneg r,lens_nonneg (((1-t)*D+t*(r-M+(r-M)))/2)]
  · exact mixed
  · simpa only [score,add_comm] using mixed
  let z := ((1-t)*D+t*(M-r+D+(M-r+D)))/2
  have high : 2*D/3 ≤ z := by
    unfold z
    linarith only [mul_le_mul_of_nonneg_right weights.1 dp,
      mul_nonneg tp.le (sub_nonneg.mpr rm),dp]
  have pay : lens D ≤ 3*lens z := by
    have step := chord (show 0 ≤ D/2 by positivity) (show D/2 ≤ 2*D/3 by linarith only [dp])
    rw [lens_zero,mul_zero] at step
    rcases dp.eq_or_lt with eq|lt
    · rw [← eq,lens_zero]
      exact mul_nonneg (by norm_num) (lens_nonneg _)
    have grow : 4*lens (D/2) ≤ 3*lens (2*D/3) := by
      apply le_of_mul_le_mul_left _ lt
      linarith only [step]
    linarith only [half D,grow,lens_mono (by positivity) high]
  have save := mul_le_mul_of_nonneg_left (lens_mono dp dr)
    (show 0 ≤ 2*t-2/3 by linarith only [weights.1])
  change (2/3)*lens r + (t*(_+_)-2*lens z) ≤ _
  linarith only [b,save,pay]

private theorem box {D r M u v : ℝ} (dp : 0 ≤ D) (dr : D ≤ r) (rm : r ≤ M)
    (hu : u ∈ Set.Icc (r-M) (M-r+D)) (hv : v ∈ Set.Icc (r-M) (M-r+D)) :
    (2/3)*lens r + score D u v ≤ 2*t*lens M := by
  have step {x y : ℝ} (hy : y ∈ Set.Icc (r-M) (M-r+D)) :
      ∃ w, (w = r-M ∨ w = M-r+D) ∧ score D y x ≤ score D w x :=
    (endpoint (D := D) x hy).elim (fun h => ⟨_,.inl rfl,h⟩) (fun h => ⟨_,.inr rfl,h⟩)
  obtain ⟨a,ha,ca⟩ := step (x := v) hu
  obtain ⟨b,hb,cb⟩ := step (x := a) hv
  have swap (x y) : score D x y = score D y x := by rw [score,score,add_comm x,add_comm (lens x)]
  rw [swap v,swap b] at cb
  exact (add_le_add le_rfl (ca.trans cb)).trans (corners dp dr rm a b ha hb)

private noncomputable def defect (x y : CutProfile) :=
  squarePrice (stackPair x y) - 2*log (squareRate x + squareRate y)

private theorem swap (x y : CutProfile) : defect x y = defect y x := by
  rw [defect,defect,add_comm (squareRate x),show stackPair x y = stackPair y x by
    funext i; rw [stackPair,stackPair,add_comm]]

private theorem center (x y : CutProfile) :
    defect x y = (1-t)*moment x y + score (drift x y) (x 4-y 4) (x 5-y 5) := by
  have identity (a b : ℝ) : log (exp a + exp b) = (a+b)/2 + log 2 + lens (a-b) := by
    have e : exp a + exp b = exp b * (1 + exp (a-b)) := by
      rw [mul_add,mul_one,← Real.exp_add,show b+(a-b)=a by ring,add_comm]
    rw [lens_formula,softplus,e,Real.log_mul (by positivity) (by positivity),Real.log_exp]
    ring
  have dif : squarePrice x/2 - squarePrice y/2 =
      ((1-t)*drift x y+t*(x 4-y 4+(x 5-y 5)))/2 := by
    unfold squarePrice squareSiteWeight drift total
    ring
  rw [defect,squareRate,squareRate,identity,dif]
  simp only [squarePrice,squareSiteWeight,stackPair,identity,moment,total,score]
  ring

private theorem positive {z : ℝ} (h : z ≠ 0) : 0 < lens z :=
  Real.log_pos (Real.one_lt_cosh.mpr (div_ne_zero h (by norm_num)))

private theorem oriented {L : ℝ} {x y : CutProfile}
    (ax : RectRealFaceRelaxation L x) (ay : RectRealFaceRelaxation L y)
    (pos : 0 ≤ drift x y) :
    defect x y ≤ 2*t*lens (2*L) ∧
      (defect x y = 2*t*lens (2*L) →
        |x 5-y 5| = 2*L ∧ x 4-y 4 = -(x 5-y 5)) := by
  obtain ⟨r,dr,rm,j,u,v⟩ := geometry ax ay pos
  have b := box pos dr rm u v
  have slack := mul_le_mul_of_nonneg_left j (show 0 ≤ 1-t by linarith only [weights.2])
  have extra := mul_le_mul_of_nonneg_right weights.1 (lens_nonneg r)
  rw [center]
  refine ⟨by linarith only [b,slack,extra,lens_nonneg r],?_⟩
  intro eq
  have z : r = 0 := by
    by_contra ne
    linarith only [b,eq,slack,extra,positive ne]
  have dz := le_antisymm (dr.trans_eq z) pos
  rw [z,lens_zero] at j
  rw [score,dz,mul_zero,zero_add] at eq
  have h := mul_le_mul_of_nonneg_left j (show 0 ≤ 1-t by linarith only [weights.2])
  rw [mul_zero] at h
  have p := mul_le_mul_of_nonneg_left (band_cost ax ay) tp.le
  have vr : |x 5-y 5| ≤ 2*L := by
    rw [z,dz] at v
    exact abs_le.mpr ⟨by linarith only [v.1],by linarith only [v.2]⟩
  have q := lens_mono (abs_nonneg _) vr
  rw [lens_abs] at q
  let w := t*(x 4-y 4+(x 5-y 5))/2
  have cost : lens w ≤ 0 := by linarith only [eq,h,p,mul_le_mul_of_nonneg_left q tp.le]
  have wz : w = 0 := Classical.byContradiction fun ne => (positive ne).not_ge cost
  constructor
  · refine vr.eq_or_lt.resolve_right fun lt => ?_
    have strict := Real.log_lt_log (Real.cosh_pos _) (Real.cosh_lt_cosh.mpr
      (show |(x 5-y 5)/2| < |2*L/2| by
        rw [abs_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
        exact div_lt_div_of_pos_right (lt.trans_le (le_abs_self _)) (by norm_num)))
    change lens (x 5-y 5) < lens (2*L) at strict
    linarith only [eq,h,p,mul_lt_mul_of_pos_left strict tp,lens_nonneg w]
  have cancel : x 4-y 4+(x 5-y 5) = 0 := by
    unfold w at wz
    exact (mul_eq_zero.mp ((div_eq_zero_iff.mp wz).resolve_right (by norm_num))).resolve_left tp.ne'
  exact eq_neg_of_add_eq_zero_left cancel

private theorem classify {L : ℝ} {x y : CutProfile}
    (ax : RectRealFaceRelaxation L x) (ay : RectRealFaceRelaxation L y) :
    defect x y ≤ 2*t*lens (2*L) ∧ (defect x y = 2*t*lens (2*L) ↔
      (x = row L L ∧ y = other L L) ∨ (y = row L L ∧ x = other L L)) := by
  have result : defect x y ≤ 2*t*lens (2*L) ∧ (defect x y = 2*t*lens (2*L) →
      |x 5-y 5| = 2*L ∧ x 4-y 4 = -(x 5-y 5)) := by
    rcases le_total 0 (drift x y) with pos|neg
    · exact oriented ax ay pos
    have p : 0 ≤ drift y x := by unfold drift at *; linarith only [neg]
    obtain ⟨b,h⟩ := oriented ay ax p
    rw [swap]
    exact ⟨b,fun e => ⟨(abs_sub_comm _ _).trans (h e).1,by linarith only [(h e).2]⟩⟩
  have win : defect (row L L) (other L L) = 2*t*lens (2*L) := by
    rw [center]
    simp only [moment,drift,total,score,row,other,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val,sub_self,lens_zero,sub_zero,zero_sub,lens_neg]
    ring_nf
    simp [lens_zero]
  refine ⟨result.1,fun eq => ?_,?_⟩
  · obtain ⟨v,u⟩ := result.2 eq
    rcases le_total 0 (x 5-y 5) with h|h
    · rw [abs_of_nonneg h] at v
      exact .inl (full_profiles ax ay (by rw [u,v]) v)
    rw [abs_of_nonpos h] at v
    exact .inr (full_profiles ay ax (by linarith only [u,v]) (by linarith only [v]))
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact win
  exact (swap _ _).trans win

open Ranks
variable {K : Type} [Field K] {d : ℕ}

private theorem faces {X : Array4 K} (h : ValidArray d X) :
    RectRealFaceRelaxation (log d) (logProfile X) := by
  rw [← logCuts]
  exact (pin.1 d _ (fits h)).1

private theorem ranks {X : Array4 K} (h : ValidArray d X) (hd : 0 < d) :
    (logProfile X = row (log d) (log d) ↔ flatteningRanks X = squareFullVertTuple d) ∧
    (logProfile X = other (log d) (log d) ↔ flatteningRanks X = squareFullHorizTuple d) := by
  constructor <;> apply identify h <;> intro i <;> fin_cases i <;>
    simp [row,other,squareFullVertTuple,squareFullHorizTuple,Real.exp_add,
      Real.exp_log (Nat.cast_pos.mpr hd),pow_two]

private theorem evaluate (T : Fin 2 → Array4 K) (h : ∀ j, ValidArray d (T j)) :
    E_uniform T = defect (logProfile (T 0)) (logProfile (T 1)) := by
  have e : weightedSquareProfile T (fun _ => 1) =
      stackPair (logProfile (T 0)) (logProfile (T 1)) := by
    funext i
    simp only [weightedSquareProfile,Fin.sum_univ_two,one_mul,stackPair,expProfile (h _)]
  simp only [E_uniform,E_weighted,e,defect,Fin.sum_univ_two,one_mul]

/-- Two uniform square inputs have the full-matching optimum in every dimension.
The two orientations are interchangeable, and this is the only equality case
at the level of cut ranks. -/
theorem square_two_summand_optimum (K : Type) [Field K] (d : ℕ) (hd : 2 ≤ d) :
    (∀ T : Fin 2 → Array4 K, (∀ j, ValidArray d (T j)) →
      E_uniform T ≤ squareEvenBenchmark d ∧
      (E_uniform T = squareEvenBenchmark d ↔
        UnorderedRankPair (flatteningRanks (T 0)) (flatteningRanks (T 1))
          (squareFullVertTuple d) (squareFullHorizTuple d))) ∧
    (∃ T : Fin 2 → Array4 K, (∀ j, ValidArray d (T j)) ∧ E_uniform T = squareEvenBenchmark d) := by
  have dp : 0 < d := by omega
  have dp' : 0 < (d:ℝ) := Nat.cast_pos.mpr dp
  have benchmark : squareEvenBenchmark d = 2*t*lens (2*log d) := by
    rw [squareEvenBenchmark,lens,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
      Real.cosh_eq,Real.exp_neg,Real.exp_log dp']
    congr 2
    field_simp
  constructor
  · intro T h
    rw [evaluate T h,benchmark,UnorderedRankPair,← (ranks (h 0) dp).1,
      ← (ranks (h 1) dp).2,← (ranks (h 1) dp).1,← (ranks (h 0) dp).2]
    simpa only [and_comm] using classify (faces (h 0)) (faces (h 1))
  let T := ![pack (wireTensor K d d),aspectTwoFullWire K d]
  have valid : ∀ j : Fin 2, ValidArray d (T j) := by
    intro j
    fin_cases j
    · exact (wire K d d d dp dp le_rfl le_rfl).1
    exact (wire K d d d dp dp le_rfl le_rfl).2
  refine ⟨T,valid,?_⟩
  rw [evaluate T valid,benchmark]
  refine (classify (faces (valid 0)) (faces (valid 1))).2.mpr (.inl
    ⟨(ranks (valid 0) dp).1.mpr ?_,(ranks (valid 1) dp).2.mpr ?_⟩)
  · change rawRanks (wireTensor K d d) = _
    rw [wireRanks K d d dp dp,← pow_two]
    rfl
  change rawRanks (turnArray (wireTensor K d d)) = _
  rw [rotatedRanks K d d dp dp,← pow_two]
  rfl

end Proof.SquarePair
