import RectCutRank.Proof.Stretch23.Sites
import RectCutRank.Proof.Stretch23.Reverse
import RectCutRank.Proof.Stretch23.Wire

namespace Proof.Cutoff

open Spec Real Aspect

/-- Centering removes the affine terms because the weights sum to three. -/
theorem centered (x y : CutProfile) :
    E_2 2 x y = S*moment x y+p*lens (x 4-y 4)+q*lens (x 5-y 5)-3*lens (tilt x y) := by
  rw [(localize.1 _ _).1]
  simp only [value,C,total,moment,S,lens_formula]
  have h := tilt_eq x y
  unfold S drift total at h
  linarith only [h,congrArg (· * log 2) sumWeights]

variable {L : ℝ} {x y : CutProfile}

theorem reverse_bound (big : log 23 ≤ L) (ax : RectRealFaceRelaxation L x)
    (ay : RectRealFaceRelaxation L y) (dir : y 5 ≤ x 5) (ord : total y ≤ total x) :
    E_2 2 x y ≤ W L 0 := by
  let h := L-rad x y/2
  obtain ⟨l,r,sites⟩ := radius_sites ax ay
  obtain ⟨m,n⟩ := reverse_axes ax ay ord
  have a : -2*h ≤ x 4-y 4 := by unfold h; linarith only [m]
  have b : (x 5-y 5)-2*h ≤ drift x y := by unfold h; linarith only [n]
  have mean : 2*((x 5-y 5)-h) ≤ 3*tilt x y := by
    linarith only [tilt_eq x y,mul_le_mul_of_nonneg_left a ppos.le,
      mul_le_mul_of_nonneg_left b Spos.le,congrArg (· * h) Sp,congrArg (· * (x 5-y 5)) Sq]
  have cost := reverse_cost (J := moment x y) big (by unfold h;linarith only [r])
    (by unfold h;linarith only [l]) (sub_nonneg.mpr dir) mean
    (by unfold h;linarith only [sites])
  rw [centered,wire_zero]
  linarith only [cost,mul_le_mul_of_nonneg_left (band_cost ax ay) ppos.le]

theorem short_bound (big : log 23 ≤ L) (ax : RectRealFaceRelaxation L x)
    (ay : RectRealFaceRelaxation L y) (dir : y 5 ≤ x 5) (ord : total x ≤ total y)
    (short : x 5-y 5 ≤ L) : E_2 2 x y ≤ W L 0 := by
  have pos : 0 < L := by linarith only [big,log23_three]
  have a := (radius_sites ax ay).2.2
  have b := mul_le_mul_of_nonneg_right (paired_sites ax ay ord).1 (lens_nonneg L)
  have c := slope (sub_nonneg.mpr dir) short
  have pay : S*moment x y + q*lens (x 5-y 5) ≤ 2*lens L := by
    apply le_of_mul_le_mul_left _ pos
    have v := mul_nonneg (show 0 ≤ q-S by linarith only [Sq,qlo])
      (mul_nonneg (sub_nonneg.mpr short) (lens_nonneg L))
    linarith only [mul_le_mul_of_nonneg_left (a.trans b) Spos.le,
      mul_le_mul_of_nonneg_left c qpos.le,v,congrArg (· * (L*lens L)) Sq]
  rw [centered,wire_zero]
  linarith only [pay,mul_le_mul_of_nonneg_left (band_cost ax ay) ppos.le,lens_nonneg (tilt x y)]

/-- Beyond the one-side wire, keep the loss on the mean explicitly.
A nonzero horizontal band of x or vertical band of y raises this mean. -/
theorem projection {c : ℝ} (ax : RectRealFaceRelaxation L x) (ay : RectRealFaceRelaxation L y)
    (ord : total x ≤ total y) (hv : x 5-y 5 = L+c) :
    2*c+p*(2*L+(x 4-y 4))+S*y 5 ≤ 3*tilt x y ∧
    E_2 2 x y ≤ W L c-3*(lens (tilt x y)-lens (2*c/3)) := by
  have a := (band_bounds ax).2.2.2.2.1
  have b := (band_bounds ay).2.2.2.2.2
  have low : c-L+y 5 ≤ drift x y := by unfold drift; linarith only [a,b,hv]
  constructor
  · rw [tilt_eq,hv]
    linarith only [mul_le_mul_of_nonneg_left low Spos.le,
      congrArg (· * L) Sq,congrArg (· * L) Sp,congrArg (· * c) Sq]
  have sites := (paired_sites ax ay ord).2
  rw [hv] at sites
  rw [centered,hv,wire_center]
  linarith only [mul_le_mul_of_nonneg_left sites Spos.le,
    mul_le_mul_of_nonneg_left (band_cost ax ay) ppos.le]

end Proof.Cutoff
