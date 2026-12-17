import RectCutRank.Spec.Headlines

/-!
# Sharp bound at aspect two for all dimensions from 23 onward

`Proof.AspectTwoSharpCutoff23` proves this statement over every field.
-/

namespace Conditional

open Spec

/-- The bound, equality cases, realizing arrays and gap to the real relaxation
    hold as soon as `23 ≤ d`. -/
def AspectTwoSharpCutoff23 : Prop :=
  ∀ (K : Type) [Field K] (d : ℕ), 23 ≤ d →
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
      aspectTwoWireOptimum (Real.log (d : ℝ)) + (1 : ℝ) / 200000 < E_2 2 x y)

end Conditional
