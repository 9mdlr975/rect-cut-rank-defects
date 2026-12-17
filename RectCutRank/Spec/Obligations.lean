import RectCutRank.Spec.Headlines
import Mathlib.Data.Rat.Floor

/-!
# Nonemptiness of the parameter domains

The lemmas exhibit admissible parameters (`O1`), inhabitants of quantified
domains (`O2`) and elements of bounding sets (`O3`).
-/

namespace Spec

namespace FourThirdsBinaryDuel

theorem O1 : ∃ (K : Type) (_ : Field K), True :=
  ⟨ℝ, inferInstance, trivial⟩

theorem O2 : Nonempty Type :=
  ⟨ℝ⟩

end FourThirdsBinaryDuel

namespace BinarySevenTransitions

theorem O1 : ∃ (K : Type) (_ : Field K), True :=
  ⟨ℝ, inferInstance, trivial⟩

theorem O2 : Nonempty Type :=
  ⟨ℝ⟩

end BinarySevenTransitions

namespace RectangleSpectralAsymptotics

theorem O1 : ∃ R : ℝ, R ∈ Set.Ioi (1 : ℝ) :=
  ⟨2, show (1 : ℝ) < 2 by norm_num⟩

theorem O2 : Nonempty ℝ :=
  ⟨2⟩

theorem O3 : (Set.Ioi (1 : ℝ)).Nonempty :=
  ⟨2, show (1 : ℝ) < 2 by norm_num⟩

end RectangleSpectralAsymptotics

namespace AspectTwoTensorOptimum

theorem O1 : ∃ (K : Type) (_ : Field K) (d : ℕ), 50 ≤ Real.log (d : ℝ) := by
  obtain ⟨d, hd⟩ := exists_nat_gt (Real.exp 50)
  refine ⟨ℝ, inferInstance, d, ?_⟩
  rw [← Real.log_exp 50]
  exact Real.log_le_log (Real.exp_pos 50) hd.le

theorem O2 : Nonempty Type ∧ Nonempty ℕ :=
  ⟨⟨ℝ⟩, ⟨0⟩⟩

end AspectTwoTensorOptimum

namespace EvenSquareDimensionSixTransition

theorem O1 : ∃ (K : Type) (_ : Field K), True :=
  ⟨ℝ, inferInstance, trivial⟩

theorem O2 : Nonempty Type :=
  ⟨ℝ⟩

end EvenSquareDimensionSixTransition

namespace WeightedSquareMinBlocksAndRationalExclusion

theorem O1 : ∃ (K : Type) (_ : Field K) (d : ℕ), 6 ≤ d :=
  ⟨ℝ, inferInstance, 6, le_rfl⟩

theorem O2 : Nonempty Type ∧ Nonempty ℕ :=
  ⟨⟨ℝ⟩, ⟨6⟩⟩

end WeightedSquareMinBlocksAndRationalExclusion

end Spec
