import RectCutRank.Spec.Defs

/-!
# Statements for rectangular and square cut-rank defects

The first four statements concern the spectral curve and the binary phase
diagram. The fifth gives a sufficient bound at aspect two. The sharp result
for all dimensions is `RectCutRank.AspectTwo.aspectTwo_cutoff_iff_ge_2`.
The last two statements concern uniform and weighted sums on the square.
-/

namespace Spec

open Real Set Filter

/-- Headline 1: At aspect `R = 4 / 3`, on `[log 2, log 45]`, the two-input rectangular
    spectral curve admits no continuous maximizer selection. -/
def DiscontinuousOptimizerFourThirds : Prop :=
  (∀ L ∈ Icc (Real.log 2) (Real.log 45),
    StrictMonoOn (rectSpectralCurve ((4 : ℝ) / 3) L) (Icc (2 * L - (1 : ℝ) / 500) (2 * L))) ∧
  rectSpectralCurve ((4 : ℝ) / 3) (Real.log 45) (2 * Real.log 45) <
    rectSpectralCurve ((4 : ℝ) / 3) (Real.log 45) (Real.log 990) ∧
  (∃ L ∈ Ioo (Real.log 2) (Real.log 45), ∃ v : ℝ,
    v + (1 : ℝ) / 500 ≤ 2 * L ∧
    IsCurveMaximizer ((4 : ℝ) / 3) L (2 * L) ∧
    IsCurveMaximizer ((4 : ℝ) / 3) L v ∧
    ∀ r ∈ Ico (Real.log 2) L, ∀ x : ℝ, 0 ≤ x → x < 2 * r →
      rectSpectralCurve ((4 : ℝ) / 3) r x < rectSpectralCurve ((4 : ℝ) / 3) r (2 * r)) ∧
  ¬ ∃ f : ℝ → ℝ,
    ContinuousOn f (Icc (Real.log 2) (Real.log 45)) ∧
    ∀ L ∈ Icc (Real.log 2) (Real.log 45), IsCurveMaximizer ((4 : ℝ) / 3) L (f L)

/-- Headline 2: Exact `4:3` binary (`d = 2`) duel over every field `K`:
    the max-defect sharp gap is `log 180 / 3`, uniquely attained by `{P, Z}` and strictly
    separated from every other pair (`≤ log 162 / 3`, attained by complementary single-side
    wires), whereas the spectral-defect sharp optimum `fourThirdsSpectralOptimum` is
    uniquely attained by the disjoint pair `{P, Q}` and is the sole pair exceeding
    `log(5/3) / 3`. -/
def FourThirdsBinaryDuel : Prop :=
  ∀ (K : Type) [Field K],
    (∀ (X Y : Array4 K), ValidArray 2 X → ValidArray 2 Y →
      G_2_array ((4 : ℝ) / 3) X Y ≤ Real.log 180 / 3 ∧
      (G_2_array ((4 : ℝ) / 3) X Y = Real.log 180 / 3 ↔
        UnorderedRankPair (flatteningRanks X) (flatteningRanks Y) binaryTupleP binaryTupleZ) ∧
      (¬ UnorderedRankPair (flatteningRanks X) (flatteningRanks Y) binaryTupleP binaryTupleZ →
        G_2_array ((4 : ℝ) / 3) X Y ≤ Real.log 162 / 3) ∧
      E_2_array ((4 : ℝ) / 3) X Y ≤ fourThirdsSpectralOptimum ∧
      (E_2_array ((4 : ℝ) / 3) X Y = fourThirdsSpectralOptimum ↔
        UnorderedRankPair (flatteningRanks X) (flatteningRanks Y) binaryTupleP binaryTupleQ) ∧
      (Real.log ((5 : ℝ) / 3) / 3 < E_2_array ((4 : ℝ) / 3) X Y ↔
        UnorderedRankPair (flatteningRanks X) (flatteningRanks Y) binaryTupleP binaryTupleQ)) ∧
    (∃ (X Y : Array4 K), ValidArray 2 X ∧ ValidArray 2 Y ∧
      flatteningRanks X = binaryTupleP ∧ flatteningRanks Y = binaryTupleZ ∧
      G_2_array ((4 : ℝ) / 3) X Y = Real.log 180 / 3) ∧
    (∃ (X Y : Array4 K), ValidArray 2 X ∧ ValidArray 2 Y ∧
      ¬ UnorderedRankPair (flatteningRanks X) (flatteningRanks Y) binaryTupleP binaryTupleZ ∧
      G_2_array ((4 : ℝ) / 3) X Y = Real.log 162 / 3) ∧
    (∃ (X Y : Array4 K), ValidArray 2 X ∧ ValidArray 2 Y ∧
      flatteningRanks X = binaryTupleP ∧ flatteningRanks Y = binaryTupleQ ∧
      E_2_array ((4 : ℝ) / 3) X Y = fourThirdsSpectralOptimum)

/-- Headline 3: Complete binary (`d = 2`) max-defect phase diagram across all aspect ratios
    `R ≥ 1` over every field `K`: exact 22-profile
    realization, 6-finalist envelope over actual `ValidArray 2` tensors, and the exact
    7-transition re-entrant winner sequence `A, B, C, D, C, E, F, C` with unique crossings
    in the 7 open `t`-brackets of `t = 2 / (R + √(1 + R²) - 1)`. -/
def BinarySevenTransitions : Prop :=
  ∀ (K : Type) [Field K],
    binaryCatalogue.Nodup ∧ binaryCatalogue.length = 22 ∧
    (∀ (X : Array4 K), ValidArray 2 X → flatteningRanks X ∈ binaryCatalogue) ∧
    (∀ r ∈ binaryCatalogue, ∃ (X : Array4 K), ValidArray 2 X ∧ flatteningRanks X = r) ∧
    (∀ k : Fin 6, ∃ (X Y : Array4 K), ValidArray 2 X ∧ ValidArray 2 Y ∧
      flatteningRanks X = (binaryFinalists k).1 ∧
      flatteningRanks Y = (binaryFinalists k).2 ∧
      ∀ R : ℝ, 1 ≤ R → G_2_array R X Y = binaryFinalistGap R k) ∧
    (∀ R : ℝ, 1 ≤ R → ∀ (X Y : Array4 K), ValidArray 2 X → ValidArray 2 Y →
      (∀ k : Fin 6,
        BinaryPairRelated (binaryFinalists k) (flatteningRanks X, flatteningRanks Y) →
          G_2_array R X Y = binaryFinalistGap R k) ∧
      (∃ k : Fin 6,
        BinaryPairRelated (binaryFinalists k) (flatteningRanks X, flatteningRanks Y) ∨
          G_2_array R X Y < binaryFinalistGap R k)) ∧
    StrictAntiOn binaryAspectCoord (Ici (1 : ℝ)) ∧
    (∀ R ∈ Ici (1 : ℝ), binaryAspectCoord R ∈ Ioc (0 : ℝ) (Real.sqrt 2) ∧
      binaryAspectInverse (binaryAspectCoord R) = R) ∧
    (∀ t ∈ Ioc (0 : ℝ) (Real.sqrt 2),
      1 ≤ binaryAspectInverse t ∧ binaryAspectCoord (binaryAspectInverse t) = t) ∧
    (∃ τ₁ τ₂ τ₃ τ₄ τ₅ τ₆ τ₇ : ℝ,
      τ₁ ∈ Ioo ((1 : ℝ) / 2) ((3 : ℝ) / 5) ∧
      τ₂ ∈ Ioo ((2 : ℝ) / 3) ((7 : ℝ) / 10) ∧
      τ₃ ∈ Ioo ((3 : ℝ) / 4) ((4 : ℝ) / 5) ∧
      τ₄ ∈ Ioo ((4 : ℝ) / 5) (1 : ℝ) ∧
      τ₅ ∈ Ioo (1 : ℝ) ((12 : ℝ) / 11) ∧
      τ₆ ∈ Ioo ((12 : ℝ) / 11) ((10 : ℝ) / 9) ∧
      τ₇ ∈ Ioo ((23 : ℝ) / 20) ((15 : ℝ) / 13) ∧
      ∀ R ∈ Ici (1 : ℝ),
        let t := binaryAspectCoord R
        (τ₇ < t → BinaryUniqueWinner R 0) ∧
        (t = τ₇ → BinaryTransitionTie R 0 1) ∧
        (τ₆ < t ∧ t < τ₇ → BinaryUniqueWinner R 1) ∧
        (t = τ₆ → BinaryTransitionTie R 1 2) ∧
        (τ₅ < t ∧ t < τ₆ → BinaryUniqueWinner R 2) ∧
        (t = τ₅ → BinaryTransitionTie R 2 3) ∧
        (τ₄ < t ∧ t < τ₅ → BinaryUniqueWinner R 3) ∧
        (t = τ₄ → BinaryTransitionTie R 3 2) ∧
        (τ₃ < t ∧ t < τ₄ → BinaryUniqueWinner R 2) ∧
        (t = τ₃ → BinaryTransitionTie R 2 4) ∧
        (τ₂ < t ∧ t < τ₃ → BinaryUniqueWinner R 4) ∧
        (t = τ₂ → BinaryTransitionTie R 4 5) ∧
        (τ₁ < t ∧ t < τ₂ → BinaryUniqueWinner R 5) ∧
        (t = τ₁ → BinaryTransitionTie R 5 2) ∧
        (t < τ₁ → BinaryUniqueWinner R 2))

/-- Headline 4: For every aspect `R > 1`, maximizers of `rectSpectralCurve R L` exist,
    obey explicit quantitative localization around `(2 / R) L`, and every maximizing
    selection satisfies the exact centered-score and optimal-length limits. -/
def RectangleSpectralAsymptotics : Prop :=
  ∀ R ∈ Ioi (1 : ℝ),
    (∀ L : ℝ, 0 < L → ∃ v : ℝ, IsCurveMaximizer R L v) ∧
    (∀ L v : ℝ, 0 < L → IsCurveMaximizer R L v →
      |v - rectAsympCenter R * L| ≤ rectAsympBudget R ∧
      (rectAsympBudget R ≤ rectAsympSpeed R * L →
        0 ≤ rectSpectralCurve R L v - (2 * rectAsympAlpha R * L + rectAsympOffset R) ∧
        rectSpectralCurve R L v - (2 * rectAsympAlpha R * L + rectAsympOffset R) ≤
          (R + 1) * rectAsympError R L ∧
        (rectAsympRatio R L v - rectAsympAlpha R) ^ 2 ≤ 4 * rectAsympError R L)) ∧
    ∀ v : ℝ → ℝ, (∀ᶠ L in atTop, IsCurveMaximizer R L (v L)) →
      Tendsto (fun L => rectSpectralCurve R L (v L) - 2 * rectAsympAlpha R * L)
        atTop (nhds (rectAsympOffset R)) ∧
      Tendsto (fun L => v L - rectAsympCenter R * L)
        atTop (nhds (rectAsympShift R))

/-- Headline 5: Unconditional `2:1`-rectangle two-input tensor optimum over every field `K`
    and integer `d` with `Real.log d ≥ 50`: sharp upper bound at `aspectTwoWireOptimum`,
    exact equality classification on six-cut rank tuples `{(d,d,d,d,d²,1), (d,d,2,2,1,2d)}`
    (up to swap and top/bottom side symmetry), explicit wire attainment over `K`,
    and strict separation `> 1 / 200000` nats by `RectRealFaceRelaxation`. -/
def AspectTwoTensorOptimum : Prop :=
  ∀ (K : Type) [Field K] (d : ℕ), 50 ≤ Real.log (d : ℝ) →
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

/-- Headline 6: Exact uniform unit-square phase transition at local dimension `d = 6`
    over every field `K`: for `2 ≤ d ≤ 5` and every `m > 0`,
    `G_uniform_norm hm T ≤ E_uniform T ≤ squareEvenBenchmark d`, with equality in either
    iff the inputs split evenly between `(d,d,d,d,1,d²)` and `(d,d,d,d,d²,1)` (attained
    iff `2 ∣ m`); conversely, for every even `m ≥ 6` with `d ≥ 6` and every even `m ≥ 4`
    with `d ≥ 7`, an explicit `ValidArray d` tuple over `K` strictly exceeds
    `squareEvenBenchmark d`. -/
def EvenSquareDimensionSixTransition : Prop :=
  ∀ (K : Type) [Field K],
    (∀ (d : ℕ), 2 ≤ d → d ≤ 5 → ∀ (m : ℕ) (hm : 0 < m),
      (∀ (T : Fin m → Array4 K), (∀ j, ValidArray d (T j)) →
        G_uniform_norm hm T ≤ E_uniform T ∧
        E_uniform T ≤ squareEvenBenchmark d ∧
        (E_uniform T = squareEvenBenchmark d ↔ BalancedFullMatchings d T) ∧
        (G_uniform_norm hm T = squareEvenBenchmark d ↔ BalancedFullMatchings d T)) ∧
      ((∃ (T : Fin m → Array4 K), (∀ j, ValidArray d (T j)) ∧
          E_uniform T = squareEvenBenchmark d) ↔ 2 ∣ m)) ∧
    (∀ (d m : ℕ), 2 ∣ m → ((6 ≤ d ∧ 6 ≤ m) ∨ (7 ≤ d ∧ 4 ≤ m)) →
      ∃ (T : Fin m → Array4 K), (∀ j, ValidArray d (T j)) ∧
        squareEvenBenchmark d < E_uniform T)

/-- Headline 7: Weighted unit-square maximum `F(d)`, exact minimum block counts
    (`4` arbitrary positive weights; `6` with at most `2` distinct positive weights),
    and strict rational-weight-ratio exclusion for every field `K` and integer `d ≥ 6`. -/
def WeightedSquareMinBlocksAndRationalExclusion : Prop :=
  ∀ (K : Type) [Field K] (d : ℕ), 6 ≤ d →
    (∀ (m : ℕ), 0 < m → ∀ (T : Fin m → Array4 K) (u : Fin m → ℝ),
      (∀ j, ValidArray d (T j)) → (∀ j, 0 < u j) →
        E_weighted T u ≤ squareSupremum d) ∧
    (∃ (T : Fin 4 → Array4 K) (u : Fin 4 → ℝ),
      (∀ j, ValidArray d (T j)) ∧ (∀ j, 0 < u j) ∧
        E_weighted T u = squareSupremum d) ∧
    (∀ (m : ℕ), 0 < m → m ≤ 3 → ∀ (T : Fin m → Array4 K) (u : Fin m → ℝ),
      (∀ j, ValidArray d (T j)) → (∀ j, 0 < u j) →
        E_weighted T u < squareSupremum d) ∧
    (∃ (T : Fin 6 → Array4 K) (u : Fin 6 → ℝ),
      (∀ j, ValidArray d (T j)) ∧ AtMostTwoPosWeights u ∧
        E_weighted T u = squareSupremum d) ∧
    (∀ (m : ℕ), 0 < m → m ≤ 5 → ∀ (T : Fin m → Array4 K) (u : Fin m → ℝ),
      (∀ j, ValidArray d (T j)) → AtMostTwoPosWeights u →
        E_weighted T u < squareSupremum d) ∧
    (∀ (m : ℕ), 0 < m → ∀ (T : Fin m → Array4 K) (u : Fin m → ℝ),
      (∀ j, ValidArray d (T j)) → (∀ j, 0 < u j) → RationalWeightRatios u →
        E_weighted T u < squareSupremum d)

end Spec
