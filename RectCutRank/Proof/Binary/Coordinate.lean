import RectCutRank.Proof.Binary.Model

namespace Proof.Binary.Diagram

open Real Set Spec
open Proof.Aspect (Shape)


theorem algebra (R : ℝ) (hr : 1 ≤ R) :
    coord R = 2/(R+√(1+R^2)-1) ∧
    ∀ X : Duel, gap R X = (√(1+R^2)-1)/2 * value (coord R) X := by
  let H := √(1+R^2)
  have sq : H^2 = 1+R^2 := Real.sq_sqrt (by positivity)
  have hp : 1 < H := by
    unfold H
    exact (Real.lt_sqrt (by norm_num)).mpr (by nlinarith only [hr])
  have h1 := sub_pos.mpr hp
  have h2 : 0 < R+H-1 := by linarith only [hr,hp]
  constructor
  · apply (div_eq_div_iff h1.ne' h2.ne').mpr
    change (1+R-H)*(R+H-1) = 2*(H-1)
    linarith only [sq]
  let t := coord R
  have scale (x : Shape) : cost R x = (H-1)/2 * quad t t x := by
    have a : (H-1)*t = 1+R-H := mul_div_cancel₀ _ h1.ne'
    have b : (H-1)*t^2 = 2*(H-R) := by
      apply mul_left_cancel₀ h1.ne'
      rw [show (H-1)*((H-1)*t^2) = ((H-1)*t)^2 by ring,a]
      linarith only [sq]
    change (1+R-H)/2*log (siteProd x)+(H-R)*log (horizontal x)+(H-1)*log (vertical x) = _
    unfold quad
    linarith only [congrArg (· * log (siteProd x)) a,congrArg (· * log (horizontal x)) b]
  intro X
  rw [gap,scale,scale,scale,← mul_max_of_nonneg _ _ (by positivity : 0 ≤ (H-1)/2),← mul_sub]
  rfl

theorem anti : StrictAntiOn coord (Ici 1) := by
  intro x hx y hy lt
  rw [(algebra y hy).1,(algebra x hx).1]
  apply div_lt_div_of_pos_left (by norm_num)
  · have p : 0 < √(1+x^2) := by positivity
    linarith only [p,show 1 ≤ x from hx]
  have n : 0 ≤ x := zero_le_one.trans hx
  linarith only [lt,Real.sqrt_le_sqrt (add_le_add (le_refl (1:ℝ))
    (pow_le_pow_left₀ n lt.le 2))]

theorem forward (R : ℝ) (hr : R ∈ Ici 1) : coord R ∈ Ioc 0 (√2) ∧
    ∀ X : Duel, gap R X = (√(1+R^2)-1)/2 * value (coord R) X := by
  refine ⟨⟨?_,(anti.antitoneOn (show (1:ℝ) ∈ Ici 1 from mem_Ici.mpr le_rfl) hr hr).trans_eq ?_⟩,(algebra R hr).2⟩
  · rw [(algebra R hr).1]
    exact div_pos (by norm_num) (by
      linarith only [show 1 ≤ R from hr,show 0 < √(1+R^2) by positivity])
  rw [(algebra 1 le_rfl).1]
  norm_num

theorem onto (t : ℝ) (ht : t ∈ Ioc 0 (√2)) : 1 ≤ inverse t ∧ coord (inverse t) = t := by
  have h := ht.1
  have e : 1 ≤ inverse t := by
    have u := pow_le_pow_left₀ h.le ht.2 2
    rw [Real.sq_sqrt (by norm_num)] at u
    unfold inverse
    rw [le_div_iff₀ (by positivity)]
    linarith only [u]
  have hH : √(1+(inverse t)^2) = 1+2/(t*(t+2)) := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
    unfold inverse
    field_simp
    ring
  refine ⟨e,?_⟩
  rw [(algebra _ e).1,hH,show inverse t + (1+2/(t*(t+2))) - 1 = 2/t by
    unfold inverse; field_simp; ring]
  field_simp

theorem coord_eq {R : ℝ} (h : 1 ≤ R) : coord R = binaryAspectCoord R :=
  (algebra R h).1

theorem coord_anti : StrictAntiOn binaryAspectCoord (Ici 1) := by
  intro x hx y hy lt
  rw [← coord_eq hx,← coord_eq hy]
  exact anti hx hy lt

theorem coord_onto : ∀ t ∈ Ioc (0:ℝ) (√2),
    1 ≤ binaryAspectInverse t ∧ binaryAspectCoord (binaryAspectInverse t) = t := by
  intro t ht
  obtain ⟨h,e⟩ := onto t ht
  exact ⟨h,(coord_eq h).symm.trans e⟩

theorem coord_forward : ∀ R ∈ Ici (1:ℝ), binaryAspectCoord R ∈ Ioc 0 (√2) ∧
    binaryAspectInverse (binaryAspectCoord R) = R := by
  intro R h
  have mem := (coord_eq h) ▸ (forward R h).1
  obtain ⟨le,eq⟩ := coord_onto _ mem
  exact ⟨mem,coord_anti.injOn le h eq⟩

end Proof.Binary.Diagram
