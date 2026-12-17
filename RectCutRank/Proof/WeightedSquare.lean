import RectCutRank.Proof.Counting
import RectCutRank.Proof.Witnesses
import Mathlib.NumberTheory.Real.Irrational

namespace Proof

open Spec Square Real

/-- Normalize at a single block. The common scale cancels and both rank totals
are positive, even for a singleton family. -/
private theorem rational_obstruction {K : Type} [Field K] {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    {T : Fin m → Array4 K} {u : Fin m → ℝ} (ht : ∀ j, ValidArray d (T j))
    (hu : ∀ j, 0 < u j) (hr : RationalWeightRatios u) :
    ¬ Balanced (log d) (totals T u) := by
  intro bal
  let j₀ : Fin m := ⟨0,hm⟩
  choose q hq using fun i => hr i j₀
  let r (k : Fin 6) : ℚ := ∑ i, q i * flatteningRanks (T i) k
  have scaled (k) : (r k : ℝ) = totals T u k / u j₀ := by
    unfold r totals
    rw [div_eq_mul_inv,Finset.sum_mul]
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    rw [← hq,div_mul_eq_mul_div,div_eq_mul_inv]
    rfl
  let t : ℚ := r 4 / r 0
  have et : (t : ℝ) = totals T u 4 / totals T u 0 := by
    rw [show t = r 4 / r 0 from rfl, Rat.cast_div, scaled, scaled, div_div_div_cancel_right₀ (hu j₀).ne']
  have tp : 0 < (t : ℝ) := et.symm ▸ div_pos (total_pos hm ht hu 4) (total_pos hm ht hu 0)
  have e : squareEta (log d) = √2 * (t : ℝ) := by
    rw [et,← mul_div_assoc,← bal.2.2.2.2,mul_div_cancel_right₀ _ (total_pos hm ht hu 0).ne']
  have dp : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have zp : 0 < squareZ (log d) := exp_pos _
  have dz : squareZ (log d)^2 = (d:ℝ) := by
    rw [squareZ,pow_two,← Real.exp_add,add_halves,Real.exp_log dp]
  have key : (√2 * (t:ℝ) - 1) * squareZ (log d) = (d:ℝ) + 1 := by
    rw [← e,squareEta,sub_mul,add_mul,one_div_mul_cancel zp.ne']
    linarith only [dz]
  have sq := congrArg (· ^ 2) key
  rw [mul_pow,dz,sub_sq,mul_pow,Real.sq_sqrt (by norm_num)] at sq
  apply irrational_sqrt_two.ne_rat (((2*t^2+1)*d-(d+1)^2)/(2*t*d))
  push_cast
  rw [eq_div_iff (by positivity)]
  linarith only [sq]

namespace Square

/-- No family of one to three positively weighted blocks attains F(d). -/
theorem strict_below_four {K : Type} [Field K] {d : ℕ} (hd : 6 ≤ d)
    (m : ℕ) (hm : 0 < m) (small : m ≤ 3) (T : Fin m → Array4 K) (u : Fin m → ℝ)
    (ht : ∀ j, ValidArray d (T j)) (hu : ∀ j, 0 < u j) :
    E_weighted T u < squareSupremum d := by
  by_contra! rev
  obtain ⟨contacts,bal⟩ := (weighted hd hm ht hu).2 rev
  choose k hk using contacts
  rw [group hk] at bal
  have size := (minimum hd hm k hu bal).1
  omega

/-- With at most two positive weight values, even five blocks fall short. -/
theorem strict_below_six_two_weights {K : Type} [Field K] {d : ℕ} (hd : 6 ≤ d)
    (m : ℕ) (hm : 0 < m) (small : m ≤ 5) (T : Fin m → Array4 K) (u : Fin m → ℝ)
    (ht : ∀ j, ValidArray d (T j)) (two : AtMostTwoPosWeights u) :
    E_weighted T u < squareSupremum d := by
  obtain ⟨x,y,xp,yp,choices⟩ := two
  have hu (j) : 0 < u j := (choices j).elim (fun h => h.symm ▸ xp) (fun h => h.symm ▸ yp)
  by_contra! rev
  obtain ⟨contacts,bal⟩ := (weighted hd hm ht hu).2 rev
  have ind := independence (by omega) hm ht xp yp choices bal
  choose k hk using contacts
  rw [group hk] at bal
  have size := (minimum hd hm k hu bal).2 x y choices ind
  omega

end Square

theorem WeightedSquareMinBlocksAndRationalExclusion :
    Spec.WeightedSquareMinBlocksAndRationalExclusion := by
  intro K _ d hd
  refine ⟨fun m hm T u ht hu => (weighted hd hm ht hu).1, four K hd, strict_below_four hd,
    six K hd, strict_below_six_two_weights hd, ?_⟩
  intro m hm T u ht hu hr
  by_contra! rev
  exact rational_obstruction (by omega) hm ht hu hr ((weighted hd hm ht hu).2 rev).2

end Proof
