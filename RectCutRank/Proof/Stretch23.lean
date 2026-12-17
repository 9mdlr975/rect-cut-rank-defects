import RectCutRank.Spec.Conditional
import RectCutRank.Proof.AspectTwo

/-! Consequences of the sharp classification at aspect two.
The full results, including the binary case, are in `RectCutRank.AspectTwo`. -/

namespace Proof

open Spec Real RectCutRank.AspectTwo

theorem AspectTwoSharpCutoff23 : Conditional.AspectTwoSharpCutoff23 :=
  aspectTwo_sharp_cutoff_23

theorem AspectTwoBelow23 (K : Type) [Field K] (d : ℕ) (lo : 3 ≤ d) (hi : d ≤ 22) :
    ValidArray d (pack (wireTensor K d 3)) ∧ ValidArray d (aspectTwoFullWire K d) ∧
    aspectTwoWireOptimum (log d) + 1/10000 <
      E_2_array 2 (pack (wireTensor K d 3)) (aspectTwoFullWire K d) :=
  aspectTwo_below_23_from_3 K d lo hi

theorem AspectTwoCutoffIff (K : Type) [Field K] (d : ℕ) (lo : 3 ≤ d) :
    (∀ X Y : Array4 K, ValidArray d X → ValidArray d Y →
      E_2_array 2 X Y ≤ aspectTwoWireOptimum (log d)) ↔ 23 ≤ d := by
  rw [aspectTwo_cutoff_iff_ge_2 K d (by omega)]
  omega

end Proof
