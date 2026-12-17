import RectCutRank.Proof.Stretch23.Lens

/-!
For the two edges crossed by a band, an absolute change larger than the
band budget can only be a joint increase. This observation gives both the
paired bound for decreasing total mass and a bound on its negative part
for increasing total mass.
-/

namespace Proof.Cutoff

open Spec Real Aspect

noncomputable def drift (x y : CutProfile) := (total x-total y)/2
noncomputable def rad (x y : CutProfile) := total (fun i => |x i-y i|)/2
noncomputable def moment (x y : CutProfile) := total (fun i => lens (x i-y i))/2

private def PairBudget (H a b : ℝ) :=
  -(a+b) ≤ H ∧ (|a|+|b| ≤ H ∨ |a|+|b| = a+b)

private theorem edge {L a b c d u v : ℝ} (ha : a ≤ L) (hb : b ≤ L)
    (hc : c ≤ L) (hd : d ≤ L) (hu : Face a b u) (hv : Face c d v) :
    PairBudget (2*L-(u-v)) (a-c) (b-d) := by
  have vp := (abs_nonneg _).trans hv.1
  obtain ⟨p,q⟩ := abs_le.mp hv.1
  have t : -(a-c+(b-d)) ≤ 2*L-(u-v) := by linarith only [hc,hd,hu.2,vp]
  refine ⟨t,?_⟩
  rcases le_total 0 (a-c) with x|x <;> rcases le_total 0 (b-d) with y|y
  · right
    rw [abs_of_nonneg x,abs_of_nonneg y]
  · left
    rw [abs_of_nonneg x,abs_of_nonpos y]
    linarith only [ha,p,hu.2]
  · left
    rw [abs_of_nonpos x,abs_of_nonneg y]
    linarith only [hb,q,hu.2]
  left
  rw [abs_of_nonpos x,abs_of_nonpos y]
  linarith only [t]

private theorem cap {H a b c d : ℝ} (h : PairBudget H a b) (k : PairBudget H c d)
    (ord : (a+b)+(c+d) ≤ 0) : |a|+|b| ≤ H ∧ |c|+|d| ≤ H := by
  exact ⟨h.2.elim id fun e => by linarith only [ord,k.1,e],
    k.2.elim id fun e => by linarith only [ord,h.1,e]⟩

private theorem offset {H a b c d : ℝ} (h : PairBudget H a b) (k : PairBudget H c d)
    (pos : 0 ≤ H) (ord : 0 ≤ (a+b)+(c+d)) : |a|+|b|+(|c|+|d|) ≤ 2*H+((a+b)+(c+d)) := by
  rcases h.2 with x|x <;> rcases k.2 with y|y
  · linarith only [ord,x,y]
  · linarith only [h.1,x,y]
  · linarith only [k.1,x,y]
  linarith only [x,y,pos]

variable {L : ℝ} {x y : CutProfile}

theorem band_bounds (ax : RectRealFaceRelaxation L x) :
    0 ≤ x 4 ∧ x 4 ≤ 2*L ∧ 0 ≤ x 5 ∧ x 5 ≤ 2*L ∧ 2*x 5 ≤ total x ∧ total x ≤ 4*L := by
  obtain ⟨⟨a,b,c,d⟩,ab,_,bc,da⟩ := ax
  unfold total
  exact ⟨(abs_nonneg _).trans ab.1,by linarith only [a.2,b.2,ab.2],
    (abs_nonneg _).trans bc.1,by linarith only [b.2,c.2,bc.2],
    by linarith only [bc.2,da.2],by linarith only [a.2,b.2,c.2,d.2]⟩

theorem band_cost (ax : RectRealFaceRelaxation L x) (ay : RectRealFaceRelaxation L y) :
    lens (x 4-y 4) ≤ lens (2*L) := by
  obtain ⟨a,b,_⟩ := band_bounds ax
  obtain ⟨c,d,_⟩ := band_bounds ay
  rw [← lens_abs]
  exact lens_mono (abs_nonneg _) (abs_le.mpr ⟨by linarith only [a,d],by linarith only [b,c]⟩)

theorem radius_sites (ax : RectRealFaceRelaxation L x) (ay : RectRealFaceRelaxation L y) :
    0 ≤ rad x y ∧ rad x y ≤ 2*L ∧ L*moment x y ≤ rad x y*lens L := by
  have step {a b : ℝ} (ha : a ∈ Set.Icc 0 L) (hb : b ∈ Set.Icc 0 L) :
      |a-b| ≤ L ∧ L*lens (a-b) ≤ |a-b| * lens L := by
    have r : |a-b| ≤ L := abs_le.mpr ⟨by linarith only [ha.1,hb.2],by linarith only [ha.2,hb.1]⟩
    exact ⟨r,by simpa only [lens_abs] using slope (abs_nonneg _) r⟩
  obtain ⟨a,b,c,d⟩ := ax.1
  obtain ⟨e,f,g,h⟩ := ay.1
  unfold moment rad total
  refine ⟨by positivity,?_,?_⟩
  · linarith only [(step a e).1,(step b f).1,(step c g).1,(step d h).1]
  linarith only [(step a e).2,(step b f).2,(step c g).2,(step d h).2]

/-- If the first input has the smaller singleton sum, both pairs separately
fit the remaining vertical bandwidth. -/
theorem paired_sites (ax : RectRealFaceRelaxation L x) (ay : RectRealFaceRelaxation L y)
    (ord : total x ≤ total y) :
    rad x y ≤ 2*L-(x 5-y 5) ∧ moment x y ≤ lens (2*L-(x 5-y 5)) := by
  obtain ⟨⟨a,b,c,d⟩,_,_,bc,da⟩ := ax
  obtain ⟨⟨e,f,g,h⟩,_,_,fg,he⟩ := ay
  unfold total at ord
  obtain ⟨l,r⟩ := cap (edge b.2 c.2 f.2 g.2 bc fg) (edge d.2 a.2 h.2 e.2 da he)
    (by linarith only [ord])
  have s := combine_sites (abs_nonneg _) (abs_nonneg _) l
  have t := combine_sites (abs_nonneg _) (abs_nonneg _) r
  simp only [lens_abs] at s t
  unfold rad moment total
  exact ⟨by linarith only [l,r],by linarith only [s,t]⟩

theorem reverse_axes (ax : RectRealFaceRelaxation L x) (ay : RectRealFaceRelaxation L y)
    (ord : total y ≤ total x) :
    rad x y ≤ 2*L+(x 4-y 4) ∧ rad x y ≤ 2*L-(x 5-y 5)+drift x y := by
  obtain ⟨⟨a,b,c,d⟩,ab,cd,bc,da⟩ := ax
  obtain ⟨⟨e,f,g,h⟩,ef,gh,fg,he⟩ := ay
  unfold total at ord
  obtain ⟨l,r⟩ := cap (edge e.2 f.2 a.2 b.2 ef ab) (edge g.2 h.2 c.2 d.2 gh cd)
    (by linarith only [ord])
  rw [abs_sub_comm (y 0),abs_sub_comm (y 1)] at l
  rw [abs_sub_comm (y 2),abs_sub_comm (y 3)] at r
  have hp : 0 ≤ 2*L-(x 5-y 5) := by
    linarith only [bc.2,b.2,c.2,(abs_nonneg _).trans fg.1]
  have v := offset (edge b.2 c.2 f.2 g.2 bc fg) (edge d.2 a.2 h.2 e.2 da he) hp
    (by linarith only [ord])
  unfold rad drift total
  exact ⟨by linarith only [l,r],by linarith only [v]⟩

theorem tilt_eq (x y : CutProfile) :
    3*tilt x y = S*drift x y+p*(x 4-y 4)+q*(x 5-y 5) := by
  simp only [tilt,C,total,drift,S,Pi.sub_apply]
  ring

/-- Opposite saturated bands force both full profiles already on the real faces. -/
theorem full_profiles {L : ℝ} {x y : CutProfile}
    (ax : RectRealFaceRelaxation L x) (ay : RectRealFaceRelaxation L y)
    (u : x 4-y 4 = -(2*L)) (v : x 5-y 5 = 2*L) :
    x = row L L ∧ y = other L L := by
  obtain ⟨xp,_,_,xv,_,_⟩ := band_bounds ax
  obtain ⟨_,yu,yp,_⟩ := band_bounds ay
  have a : x 4 = 0 := by linarith only [xp,yu,u]
  have b : y 4 = L+L := by linarith only [u,a]
  have c : y 5 = 0 := by linarith only [yp,xv,v]
  have d : x 5 = L+L := by linarith only [v,c]
  obtain ⟨⟨i,j,k,l⟩,_,_,bc,da⟩ := ax
  obtain ⟨⟨e,f,g,h⟩,ef,gh,_⟩ := ay
  constructor
  · funext n
    fin_cases n <;> simp [row,a,d] <;> linarith only [i.2,j.2,k.2,l.2,bc.2,da.2,d]
  funext n
  fin_cases n <;> simp [other,b,c] <;> linarith only [e.2,f.2,g.2,h.2,ef.2,gh.2,b]

end Proof.Cutoff
