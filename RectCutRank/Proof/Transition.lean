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

private noncomputable def F := rectSpectralCurve (4 / 3)

private def Top (f : ℝ → ℝ → ℝ) (L v : ℝ) :=
  v ∈ Icc 0 (2*L) ∧ ∀ x ∈ Icc 0 (2*L), f L x ≤ f L v

/- The first separated competitor and obstruction to continuous selection. -/
theorem DiscontinuousOptimizerFourThirds : Spec.DiscontinuousOptimizerFourThirds := by
  have top (a b w : ℝ) (ap : 1/2 ≤ a) (ab : a < b) (f : ℝ → ℝ → ℝ)
      (cf : Continuous (fun x : ℝ × ℝ => f x.1 x.2))
      (early : ∀ x ∈ Icc 0 (2*a), x < 2*a → f a x < f a (2*a))
      (late : w ∈ Icc 0 (2*b) ∧ w+1/500 ≤ 2*b ∧ f b (2*b) < f b w)
      (strip : ∀ L ∈ Icc a b, StrictMonoOn (f L) (Icc (2*L-1/500) (2*L))) :
      (∃ L ∈ Ioo a b, ∃ v : ℝ, v+1/500 ≤ 2*L ∧
        Top f L (2*L) ∧ Top f L v ∧
        ∀ r ∈ Ico a L, ∀ x, 0 ≤ x → x < 2*r → f r x < f r (2*r)) ∧
      ¬∃ select : ℝ → ℝ, ContinuousOn select (Icc a b) ∧
        ∀ L ∈ Icc a b, Top f L (select L) := by
    have short (L : ℝ) (li : L ∈ Icc a b) (y : ℝ) (gap : 2*L-1/500 ≤ y) (lt : y < 2*L) :
        f L y < f L (2*L) :=
      strip _ li ⟨gap,lt.le⟩ ⟨by linarith only,le_rfl⟩ lt
    have ce : Continuous (fun L => f L (2*L)) := cf.comp
      (show Continuous (fun L : ℝ => (L,2*L)) by fun_prop)
    -- Take the first point of the compact set of separated competitors.
    let region := (Icc a b ×ˢ Icc 0 (2*b)) ∩ {x : ℝ × ℝ | x.2+1/500 ≤ 2*x.1} ∩
      {x : ℝ × ℝ | f x.1 (2*x.1) ≤ f x.1 x.2}
    have compact : IsCompact region := by
      unfold region
      refine ((isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le ?_ ?_)).inter_right
        (isClosed_le (ce.comp continuous_fst) cf) <;> fun_prop
    have ne : region.Nonempty := ⟨(b,w),⟨⟨⟨ab.le,le_rfl⟩,late.1⟩,late.2.1⟩,late.2.2.le⟩
    obtain ⟨⟨L,v⟩,h,small⟩ := compact.exists_isMinOn ne continuous_fst.continuousOn
    change ((L ∈ Icc a b ∧ v ∈ Icc 0 (2*b)) ∧ v+1/500 ≤ 2*L) ∧ f L (2*L) ≤ f L v at h
    obtain ⟨⟨⟨ii,tv⟩,apart⟩,pay⟩ := h
    have vlt : v < 2*L := by linarith only [apart]
    have more : a < L := ii.1.lt_of_ne (by
      rintro e
      have f := early v (by rw [e]; exact ⟨tv.1,vlt.le⟩) (e.symm ▸ vlt)
      rw [e] at f
      exact pay.not_gt f)
    have before (r : ℝ) (ri : r ∈ Ico a L) (x : ℝ) (xp : 0 ≤ x) (xhi : x < 2*r) :
        f r x < f r (2*r) := by
      have ir : r ∈ Icc a b := ⟨ri.1,ri.2.le.trans ii.2⟩
      rcases le_total (2*r-1/500) x with l|l
      · exact short r ir x l xhi
      by_contra! better
      have mem : (r,x) ∈ region :=
        ⟨⟨⟨ir,⟨xp,by linarith only [ir.2,xhi]⟩⟩,by change x+1/500 ≤ 2*r; linarith only [l]⟩,better⟩
      exact ri.2.not_ge (show L ≤ r from small mem)
    have boundL : Top f L (2*L) := by
      refine ⟨⟨by linarith only [ap,more],le_rfl⟩,?_⟩
      intro x hx
      rcases hx.2.eq_or_lt with e|e
      · rw [e]
      have cx : Continuous (fun r => f r x) := cf.comp
        (show Continuous (fun r : ℝ => (r,x)) by fun_prop)
      apply le_of_tendsto_of_tendsto (cx.continuousWithinAt (s := Iio L) (x := L))
        (ce.continuousWithinAt (s := Iio L) (x := L))
      filter_upwards [self_mem_nhdsWithin, (lt_mem_nhds more).filter_mono nhdsWithin_le_nhds,
        (lt_mem_nhds (show x/2 < L by linarith only [e])).filter_mono nhdsWithin_le_nhds] with r lt lo g
      exact (before r ⟨lo.le,lt⟩ x hx.1 (by linarith only [g])).le
    have less : L < b := ii.2.lt_of_ne (by
      intro e
      rw [e] at boundL
      exact (boundL.2 _ late.1).not_gt late.2.2)
    have tied : Top f L v := ⟨⟨tv.1,vlt.le⟩,fun x xp => (boundL.2 _ xp).trans pay⟩
    refine ⟨⟨L,⟨more,less⟩,v,apart,boundL,tied,before⟩,?_⟩
    rintro ⟨select,cont,sel⟩
    have ua : select a = 2*a := (sel a ⟨le_rfl,ab.le⟩).1.2.eq_or_lt.resolve_right (fun lt =>
      ((sel a ⟨le_rfl,ab.le⟩).2 _ ⟨by linarith only [ap],le_rfl⟩).not_gt
        (early _ (sel a ⟨le_rfl,ab.le⟩).1 lt))
    have wb := sel b ⟨ab.le,le_rfl⟩
    have ub : select b < 2*b-1/500 := by
      by_contra! ge
      have e : f b (select b) ≤ f b (2*b) := (strip b ⟨ab.le,le_rfl⟩).monotoneOn
        ⟨ge,wb.1.2⟩ ⟨by linarith only,le_rfl⟩ wb.1.2
      exact (e.trans_lt late.2.2).not_ge (wb.2 _ late.1)
    have co : ContinuousOn (fun r => 2*r-select r) (Icc a b) :=
      ((continuous_const.mul continuous_id').continuousOn).sub cont
    obtain ⟨r,hr,root⟩ := intermediate_value_Icc ab.le co (show (1/1000:ℝ) ∈
      Icc (2*a-select a) (2*b-select b) from ⟨by linarith only [ua],by linarith only [ub]⟩)
    change 2*r-select r=1/1000 at root
    exact (short r hr (select r) (by linarith only [root]) (by linarith only [root])).not_ge
      ((sel r hr).2 _ ⟨by linarith only [ap,hr.1],le_rfl⟩)
  have formula (z : ℝ) : lens z = log (exp z + 1) - z/2 - log 2 := by
    have e : exp z + 1 = 2 * exp (z/2) * cosh (z/2) := by
      have h : exp z = exp (z/2) * exp (z/2) := by rw [← Real.exp_add, add_halves]
      rw [h, Real.cosh_eq, Real.exp_neg]
      field_simp
    rw [e, Real.log_mul (by positivity) (Real.cosh_pos _).ne',
      Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, lens]
    ring
  let d := fun z : ℝ => exp z / (exp z + 1) - 1/2
  have der (z : ℝ) : HasDerivAt lens (d z) z := by
    rw [show lens = fun z => log (exp z + 1) - z/2 - log 2 from funext formula]
    exact ((((Real.hasDerivAt_exp z).add_const 1).log (by positivity)).sub
      ((hasDerivAt_id z).div_const 2)).sub_const _
  let a := log 2
  let b := log 45
  have ea : exp a = 2 := Real.exp_log (by norm_num)
  have eb : exp b = 45 := Real.exp_log (by norm_num)
  have ap : 1/2 ≤ a := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
    rw [Real.log_inv] at h
    unfold a
    linarith only [h]
  have ab : a < b := Real.log_lt_log (by norm_num) (by norm_num)
  have root : √(1+(4/3:ℝ)^2) = 5/3 := by
    rw [show 1+(4/3:ℝ)^2 = (5/3:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num)]
  have s : 2*rectSiteWeight (4/3) = 2/3 := by unfold rectSiteWeight; rw [root]; ring
  have p : rectHorizWeight (4/3) = 1/3 := by unfold rectHorizWeight; rw [root]; ring
  have q : rectVertWeight (4/3) = 2/3 := by unfold rectVertWeight; rw [root]; ring
  let t := fun L v : ℝ => (4*v-6*L)/7
  let piece := fun L A C v : ℝ =>
    2/3*(C+lens (A-v))+1/3*lens (2*L)+2/3*lens v-7/3*lens (t L v)
  have middle (L v : ℝ) : (4/3*v-2*L)/(4/3+1) = t L v := by unfold t; ring
  have first (L v : ℝ) (le : v ≤ L) : F L v = piece L L (lens L) v := by
    unfold F rectSpectralCurve wireCurve siteCap
    rw [min_eq_left (by linarith only [le]),max_eq_right (sub_nonneg.mpr le),s,p,q,middle]
    norm_num [piece]
  have last (L v : ℝ) (le : L ≤ v) : F L v = piece L (2*L) (lens 0) v := by
    unfold F rectSpectralCurve wireCurve siteCap
    rw [min_eq_right (by linarith only [le]),max_eq_left (sub_nonpos.mpr le),s,p,q,middle,
      add_comm (lens (2*L-v))]
    norm_num [piece]
  have derivative (L A C v : ℝ) : HasDerivAt (piece L A C)
      ((2/3)*(-d (A-v)+d v-2*d (t L v))) v := by
    have dt : HasDerivAt (t L) (4/7) v := by
      simpa [t] using ((((hasDerivAt_id' v).const_mul 4).sub_const (6*L)).div_const 7)
    have df := ((der (A-v)).comp v ((hasDerivAt_id' v).const_sub A)).const_add C
    have dg := (der (t L v)).comp v dt
    convert ((((df.const_mul (2/3)).add_const (1/3*lens (2*L))).add
      ((der v).const_mul (2/3))).sub (dg.const_mul (7/3))) using 1
    · rfl
    · ring
  have strict (L A C g h : ℝ) (sign : ∀ v ∈ Ioo g h, 0 < -d (A-v)+d v-2*d (t L v)) :
      StrictMonoOn (piece L A C) (Icc g h) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
    · exact (continuous_iff_continuousAt.mpr fun v => (derivative L A C v).continuousAt).continuousOn
    rw [interior_Icc]
    intro v hv
    rw [(derivative L A C v).deriv]
    exact mul_pos (by norm_num) (sign v hv)
  let u := fun x : ℝ => x/(x+1)-1/2
  have inc {x y : ℝ} (xp : 0 < x) (h : x ≤ y) : u x ≤ u y := by
    have yp := xp.trans_le h
    unfold u
    field_simp
    linarith only [h]
  have dc {x y : ℝ} (h : x < y) : d x < d y := by
    have le := Real.exp_lt_exp.mpr h
    unfold d
    field_simp
    linarith only [le]
  have dz : d 0 = 0 := by norm_num [d]
  have low (x y : ℝ) (xp : 0 < x) (le : x ≤ exp y) : x/(x+1)-1/2 ≤ d y := inc xp le
  have high (x y : ℝ) (le : exp y ≤ x) : d y ≤ x/(x+1)-1/2 := inc (Real.exp_pos _) le
  have bound (L v w : ℝ) (vp : v ≤ 2*L) (wp : 0 < w) (h : (exp L)^2 ≤ w^7) :
      exp (t L v) ≤ w := by
    apply (pow_le_pow_iff_left₀ (Real.exp_pos _).le wp.le (by decide : (7:ℕ) ≠ 0)).mp
    rw [← Real.exp_nat_mul]
    apply le_trans _ h
    rw [pow_two,← Real.exp_add]
    exact Real.exp_le_exp.mpr (by unfold t; push_cast; linarith only [vp])
  have early : ∀ x ∈ Icc 0 (2*a), x < 2*a → F a x < F a (2*a) := by
    have pos : 0 < a := by linarith only [ap]
    have l : StrictMonoOn (piece a a (lens a)) (Icc 0 a) := by
      apply strict
      intro v hv
      rcases le_total (2*v) a with h|h
      · have g : exp (t a v) ≤ 7/10 := by
          apply (pow_le_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by decide : (7:ℕ) ≠ 0)).mp
          rw [← Real.exp_nat_mul]
          refine le_trans (b := exp (-(4*a))) (Real.exp_le_exp.mpr ?_) ?_
          · unfold t
            push_cast
            linarith only [h]
          rw [Real.exp_neg,show exp (4*a) = 2^4 by simpa only [Nat.cast_ofNat,ea] using Real.exp_nat_mul a 4]
          norm_num
        have j := high 2 (a-v) ((Real.exp_le_exp.mpr (sub_le_self _ hv.1.le)).trans_eq ea)
        linarith only [j,dc hv.1,dz,high _ _ g]
      have l : t a v < 0 := by unfold t; linarith only [pos,hv.2]
      have j : d (a-v) ≤ d v := inc (Real.exp_pos _) (Real.exp_le_exp.mpr (by linarith only [h]))
      linarith only [j,dc l,dz]
    have r : StrictMonoOn (piece a (2*a) (lens 0)) (Icc a (2*a)) := by
      apply strict
      intro v hv
      rcases le_total (2*v) (3*a) with h|h
      · have l : t a v ≤ 0 := by unfold t; linarith only [h]
        have j : d (t a v) ≤ d 0 := inc (Real.exp_pos _) (Real.exp_le_exp.mpr l)
        linarith only [j,dz,dc (show 2*a-v < v by linarith only [hv.1])]
      have v1 : 14/5 ≤ exp v := by
        apply (pow_le_pow_iff_left₀ (by norm_num) (Real.exp_pos _).le (by decide : (2:ℕ) ≠ 0)).mp
        rw [pow_two (exp _),← Real.exp_add]
        refine le_trans (b := exp (3*a)) ?_ (Real.exp_le_exp.mpr (by linarith only [h]))
        rw [show exp (3*a)=2^3 by simpa only [Nat.cast_ofNat,ea] using Real.exp_nat_mul a 3]
        norm_num
      have v2 : exp (2*a-v) ≤ 3/2 := by
        apply (pow_le_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by decide : (2:ℕ) ≠ 0)).mp
        rw [pow_two,← Real.exp_add]
        exact le_trans (Real.exp_le_exp.mpr (show 2*a-v+(2*a-v) ≤ a by linarith only [h]))
          (by rw [ea]; norm_num)
      have v3 := bound a v (5/4) hv.2.le (by norm_num) (by rw [ea]; norm_num)
      linarith only [low _ _ (by norm_num) v1,high _ _ v2,high _ _ v3]
    intro x hx xh
    rcases le_total a x with h|h
    · rw [last _ _ h,last _ _ (by linarith only [pos])]
      exact r ⟨h,xh.le⟩ ⟨by linarith only [pos],le_rfl⟩ xh
    apply lt_of_le_of_lt (b := F a a)
    · rw [first _ _ h,first _ _ le_rfl]
      exact l.monotoneOn ⟨hx.1,h⟩ ⟨pos.le,le_rfl⟩ h
    rw [last _ _ le_rfl,last _ _ (by linarith only [pos])]
    exact r ⟨le_rfl,by linarith only [pos]⟩ ⟨by linarith only [pos],le_rfl⟩ (by linarith only [pos])
  have strip (L : ℝ) (li : L ∈ Icc a b) : StrictMonoOn (F L) (Icc (2*L-1/500) (2*L)) := by
    have Lp : 1/2 ≤ L := ap.trans li.1
    have top : StrictMonoOn (piece L (2*L) (lens 0)) (Icc (2*L-1/500) (2*L)) := by
      apply strict
      intro v hv
      have x : 499/500 ≤ exp (v-2*L) :=
        (show 499/500 ≤ v-2*L+1 by linarith only [hv.1]).trans (Real.add_one_le_exp _)
      have y : exp (2*L-v) ≤ 500/499 := by
        rw [← neg_sub v,Real.exp_neg]
        rw [← one_div,div_le_iff₀ (Real.exp_pos _)]
        linarith only [x]
      have z := high _ _ y
      have lower (a : ℝ) (p : 0 < a) (h : a ≤ exp L) : a^2*(499/500) ≤ exp v := by
        refine (mul_le_mul (pow_le_pow_left₀ p.le h 2) x (by norm_num) (by positivity)).trans_eq ?_
        rw [pow_two,← Real.exp_add,← Real.exp_add,show L+L+(v-2*L)=v by ring]
      have test (a c : ℝ) (ap : 0 < a) (lo : a ≤ exp L) (hi : exp L ≤ c)
          (w : ℝ) (wp : 0 < w) (le : c^2 ≤ w^7) :
          a^2*(499/500)/(a^2*(499/500)+1)-1/2 ≤ d v ∧ d (t L v) ≤ w/(w+1)-1/2 :=
        ⟨low _ _ (by positivity) (lower _ ap lo),
          high _ _ (bound L v w hv.2.le wp ((pow_le_pow_left₀ (Real.exp_pos _).le hi 2).trans le))⟩
      have emin : 2 ≤ exp L := ea ▸ Real.exp_le_exp.mpr li.1
      have emax : exp L ≤ 45 := eb ▸ Real.exp_le_exp.mpr li.2
      rcases le_total (exp L) 5 with p|p
      · have g := test 2 5 (by norm_num) emin p (8/5) (by norm_num) (by norm_num)
        linarith only [g.1,g.2,z]
      rcases le_total (exp L) 20 with f|f
      · have g := test 5 20 (by norm_num) p f (12/5) (by norm_num) (by norm_num)
        linarith only [g.1,g.2,z]
      have g := test 20 45 (by norm_num) f emax (297/100) (by norm_num) (by norm_num)
      linarith only [g.1,g.2,z]
    intro x hx y hy xy
    rw [last _ _ (by linarith only [Lp,hx.1]),last _ _ (by linarith only [Lp,hy.1])]
    exact top hx hy xy
  have late : log 990 ∈ Icc 0 (2*b) ∧ log 990+1/500 ≤ 2*b ∧ F b (2*b) < F b (log 990) := by
    let c := log 22
    have ec : exp c = 22 := Real.exp_log (by norm_num)
    have cp : 0 < c := Real.log_pos (by norm_num)
    have cb : c+a < b := Real.exp_lt_exp.mp (by rw [Real.exp_add,ec,ea,eb]; norm_num)
    have logv : log 990 = b+c := by
      rw [← Real.log_mul (by norm_num : (45:ℝ) ≠ 0) (by norm_num : (22:ℝ) ≠ 0)]
      norm_num
    rw [logv]
    refine ⟨⟨by linarith only [ab,ap,cp],by linarith only [cb,ap]⟩,by linarith only [cb,ap],?_⟩
    have u : exp (t b (b+c)) ≤ 1972/1000 := by
      apply (pow_le_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by decide : (7:ℕ) ≠ 0)).mp
      rw [← Real.exp_nat_mul,show ((7:ℕ):ℝ)*t b (b+c) = 4*c-2*b by unfold t; push_cast; ring,
        Real.exp_sub,show exp (4*c) = 22^4 by simpa only [Nat.cast_ofNat,ec] using Real.exp_nat_mul c 4,
        show exp (2*b) = 45^2 by rw [two_mul,Real.exp_add,eb,pow_two]]
      norm_num
    have v : 2967/1000 ≤ exp (t b (2*b)) := by
      apply (pow_le_pow_iff_left₀ (by norm_num) (Real.exp_pos _).le (by decide : (7:ℕ) ≠ 0)).mp
      rw [← Real.exp_nat_mul,show ((7:ℕ):ℝ)*t b (2*b) = 2*b by unfold t; push_cast; ring,
        two_mul,Real.exp_add,eb]
      norm_num
    have gap : (2:ℝ)^2 * 2026^2 * (1972/1000+1)^7 * 45^2 <
        (45/22+1)^2 * 991^2 * (2967/1000+1)^7 * 22^2 := by norm_num
    have g := Real.log_lt_log (by norm_num) gap
    repeat' rw [Real.log_mul (by norm_num) (by norm_num)] at g
    simp only [Real.log_pow,Nat.cast_ofNat] at g
    have l := Real.log_le_log (by positivity) (add_le_add_left u 1)
    have r := Real.log_le_log (by norm_num) (add_le_add_left v 1)
    rw [last _ _ (by linarith only [ap,ab]),last _ _ (by linarith only [cp])]
    unfold piece
    rw [sub_self,show 2*b-(b+c) = b-c by ring]
    simp only [formula,Real.exp_zero,show (1:ℝ)+1=2 by norm_num,
      show exp (2*b)+1=2026 by rw [two_mul,Real.exp_add,eb]; norm_num,
      show exp (b-c)=45/22 by rw [Real.exp_sub,eb,ec],
      show exp (b+c)+1=991 by rw [Real.exp_add,eb,ec]; norm_num]
    have eh : t b (2*b)-t b (b+c) = 4*(b-c)/7 := by unfold t; ring
    linarith only [g,l,r,eh,show b = log 45 by rfl,show c = log 22 by rfl]
  have cf : Continuous (fun x : ℝ × ℝ => F x.1 x.2) := by
    have cl : Continuous lens := continuous_iff_continuousAt.mpr fun x => (der x).continuousAt
    unfold F rectSpectralCurve wireCurve siteCap
    fun_prop
  exact ⟨strip,late.2.2,top a b _ ap ab F cf early late strip⟩

end Proof
