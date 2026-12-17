import RectCutRank.Proof.Profiles
import RectCutRank.Proof.Stretch23.Binary
import RectCutRank.Proof.Stretch23.Sharpness

/-!
# Aspect two over arbitrary fields

The size-two wire is optimal at dimension two and from dimension 23 onward.
The size-three wire has larger defect throughout the intervening range. The least
threshold for a bound in every subsequent dimension is therefore 23.
-/

namespace RectCutRank.AspectTwo

open Spec Real Proof.Aspect Proof.Ranks Proof.Cutoff

private theorem chart_eq (L : ℝ) : aspectTwoWireOptimum L = W L (log 2) := by
  unfold aspectTwoWireOptimum aspectTwoChart rectSiteWeight rectHorizWeight rectVertWeight
    W chart s p q
  rw [show (1:ℝ) + 2^2 = 5 by norm_num, show (1:ℝ) + 2 = 3 by norm_num]

/-- The benchmark is realized in every dimension where both wires fit. -/
theorem aspectTwo_wire_value (K : Type) [Field K] (d : ℕ) (hd : 2 ≤ d) :
    ValidArray d (aspectTwoHalfWire K d) ∧ ValidArray d (aspectTwoFullWire K d) ∧
    E_2_array 2 (aspectTwoHalfWire K d) (aspectTwoFullWire K d) =
      aspectTwoWireOptimum (log d) := by
  have d0 : 0 < d := by omega
  have half : ValidArray d (aspectTwoHalfWire K d) :=
    (wire K d d 2 d0 (by decide) le_rfl (by omega)).1
  have full : ValidArray d (aspectTwoFullWire K d) :=
    (wire K d d d d0 d0 le_rfl le_rfl).2
  refine ⟨half,full,?_⟩
  rw [stacked half full,chart_eq]
  apply winner_value
  rw [ordered half full d0]
  refine ⟨.inl ?_,?_⟩
  · change rawRanks (wireTensor K d 2) = _
    rw [wireRanks K d 2 d0 (by decide), Nat.mul_comm d 2]
    rfl
  change rawRanks (turnArray (wireTensor K d d)) = _
  rw [rotatedRanks K d d d0 d0, ← pow_two]
  rfl

/-- At dimension two the full matchings P and Q are the unique maximizing
rank pair up to interchange. The gap to every other pair exceeds 1/1000 nat. -/
theorem aspectTwo_binary (K : Type) [Field K] (X Y : Array4 K)
    (hx : ValidArray 2 X) (hy : ValidArray 2 Y) :
    E_2_array 2 X Y ≤ aspectTwoWireOptimum (log 2) ∧
    (E_2_array 2 X Y = aspectTwoWireOptimum (log 2) ↔
      UnorderedRankPair (flatteningRanks X) (flatteningRanks Y) binaryTupleP binaryTupleQ) ∧
    (¬ UnorderedRankPair (flatteningRanks X) (flatteningRanks Y) binaryTupleP binaryTupleQ →
      E_2_array 2 X Y + 1/1000 < aspectTwoWireOptimum (log 2)) := by
  have h := solve_binary (fits hx) (fits hy)
  rw [logCuts,logCuts] at h
  have form {T U : Array4 K} (ht : ValidArray 2 T) (hu : ValidArray 2 U) :
      Winner (log 2) (logProfile T) (logProfile U) ↔
        flatteningRanks T = binaryTupleP ∧ flatteningRanks U = binaryTupleQ := by
    have e := ordered ht hu (by decide)
    norm_num only [Nat.cast_ofNat] at e
    rw [e,AspectTwoWinningOrdered,show aspectTwoHalfTupleBot 2 = aspectTwoHalfTupleTop 2 by rfl,
      or_self]
    rfl
  rw [form hx hy,form hy hx] at h
  rw [stacked hx hy,chart_eq,UnorderedRankPair]
  simpa only [and_comm] using h

/-- Every smaller dimension admitting the size-three wire has a concrete
counterexample, with a uniform positive margin over the proposed optimum. -/
theorem aspectTwo_below_23_from_3 (K : Type) [Field K] (d : ℕ) (lo : 3 ≤ d) (hi : d ≤ 22) :
    ValidArray d (pack (wireTensor K d 3)) ∧ ValidArray d (aspectTwoFullWire K d) ∧
    aspectTwoWireOptimum (log d) + 1/10000 <
      E_2_array 2 (pack (wireTensor K d 3)) (aspectTwoFullWire K d) := by
  have hd : 0 < d := by omega
  have hp : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have three := (wire K d d 3 hd (by decide) le_rfl lo).1
  have full : ValidArray d (aspectTwoFullWire K d) := (wire K d d d hd hd le_rfl le_rfl).2
  have row3 : logProfile (pack (wireTensor K d 3)) = row (log d) (log 3) := by
    funext i
    change log (rawRanks (wireTensor K d 3) i : ℝ) = _
    rw [wireRanks K d 3 hd (by decide)]
    fin_cases i <;> simp [row,Real.log_mul hp.ne' (by norm_num : (3:ℝ) ≠ 0)]
  have perp : logProfile (aspectTwoFullWire K d) = other (log d) (log d) := by
    funext i
    change log (rawRanks (turnArray (wireTensor K d d)) i : ℝ) = _
    rw [rotatedRanks K d d hd hd]
    fin_cases i <;> simp [other,Real.log_mul hp.ne' hp.ne']
  refine ⟨three,full,?_⟩
  rw [stacked three full,row3,perp,row_value,chart_eq]
  exact three_wins (by exact_mod_cast lo) (by exact_mod_cast hi)

/-- The optimum, equality classification, explicit wires and strict gap to the
real relaxation in the upper range. -/
theorem aspectTwo_sharp_cutoff_23 (K : Type) [Field K] (d : ℕ) (hd : 23 ≤ d) :
    (∀ (X Y : Array4 K), ValidArray d X → ValidArray d Y →
      E_2_array 2 X Y ≤ aspectTwoWireOptimum (Real.log (d : ℝ)) ∧
      (E_2_array 2 X Y = aspectTwoWireOptimum (Real.log (d : ℝ)) ↔
        AspectTwoWinningPair d (flatteningRanks X) (flatteningRanks Y))) ∧
    ValidArray d (aspectTwoHalfWire K d) ∧
    ValidArray d (aspectTwoFullWire K d) ∧
    E_2_array 2 (aspectTwoHalfWire K d) (aspectTwoFullWire K d) =
      aspectTwoWireOptimum (Real.log (d : ℝ)) ∧
    (∃ x y : CutProfile,
      RectRealFaceRelaxation (Real.log (d : ℝ)) x ∧
      RectRealFaceRelaxation (Real.log (d : ℝ)) y ∧
      aspectTwoWireOptimum (Real.log (d : ℝ)) + (1 : ℝ) / 200000 < E_2 2 x y) := by
  have d0 : 0 < d := by omega
  let L := log (d:ℝ)
  have big : log 23 ≤ L := Real.log_le_log (by norm_num) (by exact_mod_cast hd)
  have classify (X Y : Array4 K) (hx : ValidArray d X) (hy : ValidArray d Y) :
      E_2_array 2 X Y ≤ W L (log 2) ∧ (E_2_array 2 X Y = W L (log 2) ↔
        AspectTwoWinningPair d (flatteningRanks X) (flatteningRanks Y)) := by
    have h := solve hd (fits hx) (fits hy)
    rw [logCuts, logCuts, ordered hx hy d0, ordered hy hx d0] at h
    rw [stacked hx hy]
    exact h
  obtain ⟨a,b,c⟩ := aspectTwo_wire_value K d (by omega)
  rw [chart_eq] at c ⊢
  exact ⟨classify,a,b,c,relaxed big⟩

/-- Pointwise characterization, including the isolated binary dimension. -/
theorem aspectTwo_cutoff_iff_ge_2 (K : Type) [Field K] (d : ℕ) (hd : 2 ≤ d) :
    (∀ X Y : Array4 K, ValidArray d X → ValidArray d Y →
      E_2_array 2 X Y ≤ aspectTwoWireOptimum (log d)) ↔ d = 2 ∨ 23 ≤ d := by
  constructor
  · intro bound
    by_contra! h
    obtain ⟨x,y,gap⟩ := aspectTwo_below_23_from_3 K d (by omega) (by omega)
    linarith only [bound _ _ x y,gap]
  rintro (rfl|big) X Y hx hy
  · simpa only [Nat.cast_ofNat] using (aspectTwo_binary K X Y hx hy).1
  exact ((aspectTwo_sharp_cutoff_23 K d big).1 X Y hx hy).1

/-- The exact failure range already has witnesses with a fixed positive margin. -/
theorem aspectTwo_counterexample_iff_ge_2 (K : Type) [Field K] (d : ℕ) (hd : 2 ≤ d) :
    (∃ X Y : Array4 K, ValidArray d X ∧ ValidArray d Y ∧
      aspectTwoWireOptimum (log d) + 1/10000 < E_2_array 2 X Y) ↔ 3 ≤ d ∧ d ≤ 22 := by
  constructor
  · rintro ⟨X,Y,hx,hy,gap⟩
    have outside : ¬ (d = 2 ∨ 23 ≤ d) := by
      intro h
      linarith only [(aspectTwo_cutoff_iff_ge_2 K d hd).mpr h X Y hx hy,gap]
    omega
  rintro ⟨lo,hi⟩
  exact ⟨_,_,aspectTwo_below_23_from_3 K d lo hi⟩

/-- Quantifying over all larger dimensions restores a single sharp cutoff.
For d = 2, dimension three already refutes the proposed tail bound. -/
theorem aspectTwo_sharp_cutoff_all_d_ge_2 (K : Type) [Field K] (d : ℕ) (hd : 2 ≤ d) :
    (∀ n : ℕ, d ≤ n → ∀ X Y : Array4 K, ValidArray n X → ValidArray n Y →
      E_2_array 2 X Y ≤ aspectTwoWireOptimum (log n)) ↔ 23 ≤ d := by
  constructor
  · intro tail
    have h := (aspectTwo_cutoff_iff_ge_2 K (max 3 d) (by omega)).mp
      (tail _ (le_max_right _ _))
    omega
  intro big n hn
  exact (aspectTwo_cutoff_iff_ge_2 K n (hd.trans hn)).mpr (.inr (big.trans hn))

end RectCutRank.AspectTwo
