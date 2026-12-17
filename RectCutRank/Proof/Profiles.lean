import RectCutRank.Proof.Ranks

/-! Transfer log-profile bounds and equality cases to actual arrays over any field. -/

namespace Proof.Ranks

open Spec Real Aspect

variable {K : Type} [Field K] {d : ℕ}

theorem logCuts (T : Array4 K) :
    logs (shapeOf (flatteningRanks T)) = logProfile T := by
  funext i
  fin_cases i <;> rfl

theorem stacked {X Y : Array4 K} (hx : ValidArray d X) (hy : ValidArray d Y) :
    E_2_array 2 X Y = E_2 2 (logProfile X) (logProfile Y) := by
  have eq : logProfile (combine X Y) = stackPair (logProfile X) (logProfile Y) := by
    funext i
    rw [stackPair, expProfile hx, expProfile hy, logProfile, combineRanks, Nat.cast_add]
  rw [E_2_array, E_2, eq]

/-- Positive ranks make logarithms faithful, even at the zero log cut. -/
theorem identify {X : Array4 K} (hx : ValidArray d X) (x : CutProfile) (r : RankTuple)
    (hr : ∀ i, exp (x i) = (r i : ℝ)) : logProfile X = x ↔ flatteningRanks X = r := by
  constructor
  · intro h
    funext i
    apply Nat.cast_injective (R := ℝ)
    rw [← expProfile hx, h, hr]
  intro h
  funext i
  apply Real.exp_injective
  rw [expProfile hx, h, hr]

theorem ordered {X Y : Array4 K} (hx : ValidArray d X) (hy : ValidArray d Y)
    (hd : 0 < d) : Winner (log d) (logProfile X) (logProfile Y) ↔
    AspectTwoWinningOrdered d (flatteningRanks X) (flatteningRanks Y) := by
  unfold Winner AspectTwoWinningOrdered
  refine and_congr (or_congr (identify hx _ _ ?_) (identify hx _ _ ?_)) (identify hy _ _ ?_)
  all_goals
    intro i
    fin_cases i <;> simp [row, other, aspectTwoHalfTupleTop, aspectTwoHalfTupleBot,
      aspectTwoFullTuple, Real.exp_add, Real.exp_log (Nat.cast_pos.mpr hd),
      Real.exp_log (by norm_num : (0:ℝ) < 2), pow_two, mul_comm]

end Proof.Ranks
