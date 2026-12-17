import RectCutRank.Proof.Tangent

namespace Proof.Square

open Spec Real

noncomputable def delta (d : ℝ) := √2*(d^2+1) - 2*squareEta (log d)*d
noncomputable def numerator (d : ℝ) := 2*(d+1)*(squareEta (log d)-√2)
noncomputable def matching (d : ℝ) := numerator d / delta d
noncomputable def adjustment (d : ℝ) := 2/(d+1)

/-- The matching weight can be decreased by the full balancing adjustment. -/
theorem margins {d : ℝ} (hd : 6 ≤ d) :
    0 < delta d ∧ 0 < adjustment d ∧ adjustment d < matching d := by
  have dp : 0 < d := by linarith
  let z := squareZ (log d)
  have zp : 0 < z := Real.exp_pos _
  have zz : z^2 = d := by
    unfold z squareZ
    rw [pow_two,← Real.exp_add,add_halves,Real.exp_log dp]
  have zlo : 12/5 ≤ z := by
    apply (pow_le_pow_iff_left₀ (by norm_num) zp.le (by decide : (2:ℕ) ≠ 0)).mp
    rw [zz]
    linarith
  have low : 3 ≤ squareEta (log d) := by
    change 3 ≤ z + 1 + 1/z
    linarith [one_div_pos.mpr zp]
  have high : squareEta (log d) < 2*d/3 := by
    change z+1+1/z < 2*d/3
    rw [← zz]
    field_simp
    obtain ⟨x,hx,he⟩ := le_iff_exists_nonneg_add.mp zlo
    rw [← he,← sub_pos]
    ring_nf
    positivity
  have rt : 4/3 < √(2:ℝ) :=
    (Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 4/3)).mpr (by norm_num)
  have rt' : √(2:ℝ) < 3/2 :=
    (Real.sqrt_lt (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (0:ℝ) ≤ 3/2)).mpr (by norm_num)
  have den : 0 < delta d := by
    unfold delta
    linarith only [mul_lt_mul_of_pos_right rt (show 0 < d^2+1 by positivity),
      mul_lt_mul_of_pos_right high dp]
  refine ⟨den,by unfold adjustment; positivity,?_⟩
  unfold adjustment matching
  rw [div_lt_div_iff₀ (by positivity) den]
  unfold numerator delta
  linarith only [mul_lt_mul_of_pos_right rt' (show 0 < d^2+1 by positivity),
    mul_lt_mul_of_pos_right (show 3/2 < squareEta (log d)-√2 by linarith only [rt',low])
      (show 0 < (d+1)^2 by positivity),mul_pos (etaPos (log d)) dp,dp]

noncomputable def mix (d : ℝ) (w : Fin 6 → ℝ) : CutProfile :=
  fun i => ∑ k, w k * pattern d k i

/-- Opposite sides have equal mass. The band difference fixes the matching
    difference, and the price ratio fixes their sum. -/
theorem balance_iff {d : ℝ} (hd : 6 ≤ d) (w : Fin 6 → ℝ) :
    Balanced (log d) (mix d w) ↔
    w 2 = w 3 ∧ w 4 = w 5 ∧
    (d+1)*(w 1-w 0) = 2*(w 2-w 4) ∧
    w 0+w 1 = matching d*(w 2+w 4) := by
  have den := (margins hd).1
  have ne : d-1 ≠ 0 := by linarith
  have prod : w 0+w 1 = matching d*(w 2+w 4) ↔
      delta d*(w 0+w 1) = numerator d*(w 2+w 4) := by
    rw [matching,div_mul_eq_mul_div,eq_div_iff den.ne',mul_comm (w 0+w 1)]
  rw [prod]
  simp [Balanced,mix,pattern,Fin.sum_univ_succ]
  constructor
  · rintro ⟨h1,_,h3,h4,h5⟩
    have e : w 4 = w 5 := mul_left_cancel₀ ne (by linarith only [h1])
    have c : w 2 = w 3 := mul_left_cancel₀ ne (by linarith only [h3])
    refine ⟨c,e,?_,?_⟩
    · rw [← e,← c] at h4
      apply mul_left_cancel₀ ne
      linarith only [h4]
    rw [← e,← c] at h4 h5
    unfold delta numerator
    linarith only [h5,congrArg (· * √2) h4]
  rintro ⟨c,e,b,r⟩
  rw [← e,← c]
  unfold delta numerator at r
  refine ⟨by ring,by ring,by ring,?_,?_⟩
  · linarith only [congrArg (· * (d-1)) b]
  linarith only [r,congrArg (· * (√2*(d-1))) b]

end Proof.Square
