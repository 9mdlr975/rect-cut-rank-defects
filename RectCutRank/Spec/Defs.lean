import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Topology.ContinuousOn

/-!
# Cut ranks, rectangular geometry and direct sums

The definitions below cover the following objects.
- planar six-cut log-rank profiles and continuous real four-face relaxation
  `RectRealFaceRelaxation`,
- four-party coefficient arrays over an arbitrary `[Field K]` with local dimensions `≤ d`,
- exact rectangle Crofton weights `(s, s, s, s, p, q)` at aspect `R > 0`,
  the one-variable rectangular spectral curve `rectSpectralCurve`, the two-input
  spectral defect `E_2` / `E_2_array`, and the two-input max-defect `G_2_array`,
- the field-independent binary (`d = 2`) 22-profile catalogue, `4:3` max vs. spectral
  duel profiles `{P, Z}` and `{P, Q}`, the 6-finalist max-defect envelope, and the
  re-entrant 7-transition phase-diagram parameter `t(R) = 2 / (R + √(1 + R²) - 1)`,
- rectangular spectral asymptotics parameters for `R > 1`,
- the `2:1`-rectangle wire optimum (`aspectTwoWireOptimum`) and winning rank-tuple
  classification (`AspectTwoWinningPair`),
- Paper 1's unit-square weights, supremum ceiling `squareSupremum`, uniform spectral/max
  defects (`E_uniform`, `G_uniform_norm`, `squareEvenBenchmark`, `BalancedFullMatchings`),
  the weighted unit-square functional `E_weighted`, `AtMostTwoPosWeights`, and
  `RationalWeightRatios`.
-/

namespace Spec

open Real Set

/-! ## Planar six-cut profiles and real face relaxation -/

/-- Six planar cut values in cyclic order:
    `0: A|BCD`, `1: B|CDA`, `2: C|DAB`, `3: D|ABC`, `4: AB|CD`, `5: BC|DA`. -/
abbrev CutProfile := Fin 6 → ℝ

/-- Six planar cut ranks as natural numbers in the same cyclic order. -/
abbrev RankTuple := Fin 6 → ℕ

/-- Triangle / face inequality on a single two-site cut. -/
def Face (a b r : ℝ) : Prop :=
  |a - b| ≤ r ∧ r ≤ a + b

/-- Box constraint placing each singleton log-rank in `[0, L]`. -/
def Sites (L : ℝ) (x : CutProfile) : Prop :=
  x 0 ∈ Icc 0 L ∧ x 1 ∈ Icc 0 L ∧ x 2 ∈ Icc 0 L ∧ x 3 ∈ Icc 0 L

/-- Explicit continuous real four-face relaxation on six planar log-rank cuts
    at local log-dimension cap `L` (without integrality or rank-one propagation). -/
def RectRealFaceRelaxation (L : ℝ) (x : CutProfile) : Prop :=
  Sites L x ∧
    Face (x 0) (x 1) (x 4) ∧ Face (x 2) (x 3) (x 4) ∧
    Face (x 1) (x 2) (x 5) ∧ Face (x 3) (x 0) (x 5)

/-! ## Four-party arrays over an arbitrary field and their six flattening ranks -/

/-- Matricization of a 3-mode array `A × (B × C)`. -/
def cubeMatrix {K A B C : Type} (X : A → B → C → K) : Matrix A (B × C) K :=
  Matrix.of fun a bc => X a bc.1 bc.2

/-- Cyclic one-step rotation of the four parties `(A, B, C, D) ↦ (B, C, D, A)`. -/
def turnArray {K A B C D : Type} (X : A → B → C → D → K) : B → C → D → A → K :=
  fun b c d a => X a b c d

/-- Singleton flattening `A | (B × C × D)`. -/
def oneCut {K A B C D : Type} (X : A → B → C → D → K) : Matrix A (B × C × D) K :=
  cubeMatrix fun a b cd => X a b cd.1 cd.2

/-- Planar two-cut flattening `(A × B) | (C × D)`. -/
def twoCut {K A B C D : Type} (X : A → B → C → D → K) : Matrix (A × B) (C × D) K :=
  Matrix.of fun ab cd => X ab.1 ab.2 cd.1 cd.2

/-- Six planar flattening ranks `(A, B, C, D, AB|CD, BC|DA)` over `[Field K]`. -/
noncomputable def rawRanks {K A B C D : Type} [Field K] [Fintype A] [Fintype B]
    [Fintype C] [Fintype D] (X : A → B → C → D → K) : RankTuple :=
  ![(oneCut X).rank,
    (oneCut (turnArray X)).rank,
    (oneCut (turnArray (turnArray X))).rank,
    (oneCut (turnArray (turnArray (turnArray X)))).rank,
    (twoCut X).rank,
    (twoCut (turnArray X)).rank]

/-- A nonzero four-party array whose four local index dimensions are each at most `d`. -/
def ValidInput {K A B C D : Type} [Field K] [Fintype A] [Fintype B]
    [Fintype C] [Fintype D] (d : ℕ) (X : A → B → C → D → K) : Prop :=
  (∃ a b c e, X a b c e ≠ 0) ∧
    Fintype.card A ≤ d ∧ Fintype.card B ≤ d ∧ Fintype.card C ≤ d ∧ Fintype.card D ≤ d

/-- Bundled four-party array over `K` carrying its own finite index types. -/
abbrev Array4 (K : Type) :=
  Σ A : Type, Σ B : Type, Σ C : Type, Σ D : Type,
    Fintype A × Fintype B × Fintype C × Fintype D × (A → B → C → D → K)

/-- Pack a concrete four-party array into `Array4 K`. -/
def pack {K A B C D : Type} [a : Fintype A] [b : Fintype B] [c : Fintype C] [d : Fintype D]
    (X : A → B → C → D → K) : Array4 K :=
  ⟨A, B, C, D, a, b, c, d, X⟩

/-- Disjoint tagged direct sum of two four-party arrays (zero on every mixed tag). -/
def blockSum {K A B C D E F G H : Type} [Zero K]
    (X : A → B → C → D → K) (Y : E → F → G → H → K) :
    (A ⊕ E) → (B ⊕ F) → (C ⊕ G) → (D ⊕ H) → K
  | .inl a, .inl b, .inl c, .inl d => X a b c d
  | .inr e, .inr f, .inr g, .inr h => Y e f g h
  | _, _, _, _ => 0

/-- Direct sum on bundled `Array4 K`. -/
def combine {K : Type} [Field K] : Array4 K → Array4 K → Array4 K
  | ⟨A, B, C, D, a, b, c, d, X⟩, ⟨E, F, G, H, e, f, g, h, Y⟩ =>
    let _ : Fintype A := a
    let _ : Fintype B := b
    let _ : Fintype C := c
    let _ : Fintype D := d
    let _ : Fintype E := e
    let _ : Fintype F := f
    let _ : Fintype G := g
    let _ : Fintype H := h
    pack (blockSum X Y)

/-- Nonzero four-party array with all four local dimensions at most `d`. -/
def ValidArray {K : Type} [Field K] (d : ℕ) : Array4 K → Prop
  | ⟨A, B, C, D, a, b, c, e, X⟩ => @ValidInput K A B C D _ a b c e d X

/-- Six planar flattening ranks of a bundled four-party array. -/
noncomputable def flatteningRanks {K : Type} [Field K] : Array4 K → RankTuple
  | ⟨A, B, C, D, a, b, c, e, X⟩ => @rawRanks K A B C D _ a b c e X

/-- Natural-log six-cut rank profile of a bundled four-party array. -/
noncomputable def logProfile {K : Type} [Field K] (X : Array4 K) : CutProfile :=
  fun i => Real.log (flatteningRanks X i : ℝ)

/-- Canonical wire tensor matching `A = B` of size `m` and `C = D` of size `n`. -/
def wireTensor (K : Type) [Field K] (m n : ℕ) (a b : Fin m) (c d : Fin n) : K :=
  if a = b ∧ c = d then 1 else 0

/-! ## Exact rectangle Crofton weights, spectral curve, and two-input defects -/

/-- Singleton Crofton weight `s(R) = (1 + R - √(1 + R²)) / 2` for an `R : 1` rectangle. -/
noncomputable def rectSiteWeight (R : ℝ) : ℝ :=
  (1 + R - Real.sqrt (1 + R ^ 2)) / 2

/-- Horizontal two-cut (`AB|CD`) Crofton weight `p(R) = √(1 + R²) - R`. -/
noncomputable def rectHorizWeight (R : ℝ) : ℝ :=
  Real.sqrt (1 + R ^ 2) - R

/-- Vertical two-cut (`BC|DA`) Crofton weight `q(R) = √(1 + R²) - 1`. -/
noncomputable def rectVertWeight (R : ℝ) : ℝ :=
  Real.sqrt (1 + R ^ 2) - 1

/-- Full six-cut Crofton weight vector `(s, s, s, s, p, q)` at aspect `R`. -/
noncomputable def rectWeights (R : ℝ) : CutProfile :=
  ![rectSiteWeight R, rectSiteWeight R, rectSiteWeight R, rectSiteWeight R,
    rectHorizWeight R, rectVertWeight R]

/-- Rectangular Crofton log-rank price `C_R(x) = s(x₀+x₁+x₂+x₃) + p x₄ + q x₅`. -/
noncomputable def rectPrice (R : ℝ) (x : CutProfile) : ℝ :=
  rectSiteWeight R * (x 0 + x 1 + x 2 + x 3) +
    rectHorizWeight R * x 4 + rectVertWeight R * x 5

/-- Componentwise log-sum-exp stacking of two six-cut log-rank profiles. -/
noncomputable def stackPair (x y : CutProfile) : CutProfile :=
  fun i => Real.log (Real.exp (x i) + Real.exp (y i))

/-- Two-input rectangular spectral defect `E_2` on six-cut log-rank profiles,
    normalized by total Crofton weight `W = R + 1`. -/
noncomputable def E_2 (R : ℝ) (x y : CutProfile) : ℝ :=
  rectPrice R (stackPair x y) -
    (R + 1) * Real.log (Real.exp (rectPrice R x / (R + 1)) +
                        Real.exp (rectPrice R y / (R + 1)))

/-- Two-input rectangular spectral defect evaluated directly on the disjoint
    direct sum `combine X Y` of two four-party arrays over `K`. -/
noncomputable def E_2_array {K : Type} [Field K] (R : ℝ) (X Y : Array4 K) : ℝ :=
  rectPrice R (logProfile (combine X Y)) -
    (R + 1) * Real.log (Real.exp (rectPrice R (logProfile X) / (R + 1)) +
                        Real.exp (rectPrice R (logProfile Y) / (R + 1)))

/-- Two-input rectangular max-defect evaluated directly on the disjoint
    direct sum `combine X Y` of two four-party arrays over `K`. -/
noncomputable def G_2_array {K : Type} [Field K] (R : ℝ) (X Y : Array4 K) : ℝ :=
  rectPrice R (logProfile (combine X Y)) -
    max (rectPrice R (logProfile X)) (rectPrice R (logProfile Y))

/-- Even convex lens function `z ↦ log(cosh(z / 2))`. -/
noncomputable def lens (z : ℝ) : ℝ :=
  Real.log (Real.cosh (z / 2))

/-- Site-term contribution along the two-input rectangular wire family. -/
noncomputable def siteCap (f : ℝ → ℝ) (L t : ℝ) : ℝ :=
  f (min L (2 * L - t)) + f (max 0 (L - t))

/-- General wire-curve expression parameterized by `(R, L, S, p, q, W)`. -/
noncomputable def wireCurve (f : ℝ → ℝ) (R L S p q W t : ℝ) : ℝ :=
  S * siteCap f L t + p * f (2 * L) + q * f t - W * f ((R * t - 2 * L) / W)

/-- One-variable two-input rectangular spectral curve `Φ_R(L, v)` on `[0, 2L]`. -/
noncomputable def rectSpectralCurve (R L v : ℝ) : ℝ :=
  wireCurve lens R L (2 * rectSiteWeight R) (rectHorizWeight R) (rectVertWeight R) (R + 1) v

/-- `v` maximizes `rectSpectralCurve R L` on `[0, 2L]`. -/
def IsCurveMaximizer (R L v : ℝ) : Prop :=
  v ∈ Icc 0 (2 * L) ∧ ∀ x ∈ Icc 0 (2 * L), rectSpectralCurve R L x ≤ rectSpectralCurve R L v

/-! ## Binary (`d = 2`) rank catalogue, `4:3` duel, and 7-transition phase diagram -/

/-- Componentwise addition of two six-cut rank tuples. -/
def rankAdd (r s : RankTuple) : RankTuple :=
  fun i => r i + s i

/-- Product of the four singleton cut ranks `r₀ r₁ r₂ r₃`. -/
def rankSiteProd (r : RankTuple) : ℕ :=
  r 0 * r 1 * r 2 * r 3

/-- Natural-log six-cut profile of a rank tuple. -/
noncomputable def tupleLogProfile (r : RankTuple) : CutProfile :=
  fun i => Real.log (r i : ℝ)

/-- Two-input rectangular max-defect evaluated on a pair of six-cut rank tuples. -/
noncomputable def tupleMaxGap (R : ℝ) (r s : RankTuple) : ℝ :=
  rectPrice R (tupleLogProfile (rankAdd r s)) -
    max (rectPrice R (tupleLogProfile r)) (rectPrice R (tupleLogProfile s))

/-- Complete field-independent catalogue of all 22 realizable nonzero six-cut
    rank tuples at local dimension `d = 2`. -/
def binaryCatalogue : List RankTuple :=
  [![1, 1, 1, 1, 1, 1],
   ![1, 1, 2, 2, 1, 2],
   ![1, 2, 1, 2, 2, 2],
   ![1, 2, 2, 1, 2, 1],
   ![1, 2, 2, 2, 2, 2],
   ![2, 1, 1, 2, 2, 1],
   ![2, 1, 2, 1, 2, 2],
   ![2, 1, 2, 2, 2, 2],
   ![2, 2, 1, 1, 1, 2],
   ![2, 2, 1, 2, 2, 2],
   ![2, 2, 2, 1, 2, 2],
   ![2, 2, 2, 2, 1, 4],
   ![2, 2, 2, 2, 2, 2],
   ![2, 2, 2, 2, 2, 3],
   ![2, 2, 2, 2, 2, 4],
   ![2, 2, 2, 2, 3, 2],
   ![2, 2, 2, 2, 3, 3],
   ![2, 2, 2, 2, 3, 4],
   ![2, 2, 2, 2, 4, 1],
   ![2, 2, 2, 2, 4, 2],
   ![2, 2, 2, 2, 4, 3],
   ![2, 2, 2, 2, 4, 4]]

/-- Binary full vertical-matching rank tuple `P = (2, 2, 2, 2, 1, 4)`. -/
def binaryTupleP : RankTuple :=
  ![2, 2, 2, 2, 1, 4]

/-- Binary full horizontal-matching rank tuple `Q = (2, 2, 2, 2, 4, 1)`. -/
def binaryTupleQ : RankTuple :=
  ![2, 2, 2, 2, 4, 1]

/-- Binary non-wire-product rank tuple `Z = (2, 2, 2, 2, 4, 2)`. -/
def binaryTupleZ : RankTuple :=
  ![2, 2, 2, 2, 4, 2]

/-- Unordered equality between six-cut rank-tuple pairs `{r, s} = {p, q}`. -/
def UnorderedRankPair (r s p q : RankTuple) : Prop :=
  (r = p ∧ s = q) ∨ (r = q ∧ s = p)

/-- Exact two-input spectral optimum at local dimension `d = 2` and aspect `R = 4/3`:
    `log(32000)/3 - (7/3) * log(256^(1/7) + 64^(1/7))`. -/
noncomputable def fourThirdsSpectralOptimum : ℝ :=
  Real.log 32000 / 3 -
    ((7 : ℝ) / 3) * Real.log ((256 : ℝ) ^ ((1 : ℝ) / 7) + (64 : ℝ) ^ ((1 : ℝ) / 7))

/-- Six designated realizable binary rank-profile pairs `A, B, C, D, E, F`
    generating the exact max-defect envelope across all aspect ratios `R ≥ 1`. -/
def binaryFinalists : Fin 6 → RankTuple × RankTuple :=
  ![(binaryTupleP, binaryTupleQ),
    (binaryTupleP, ![2, 2, 2, 2, 3, 2]),
    (![1, 1, 2, 2, 1, 2], ![2, 2, 1, 1, 1, 2]),
    (binaryTupleP, binaryTupleZ),
    (![1, 2, 1, 2, 2, 2], binaryTupleQ),
    (![1, 1, 2, 2, 1, 2], binaryTupleQ)]

/-- Equality of the three rectangular rank-ratio invariants (`BC|DA`, `AB|CD`,
    and singleton product `A·B·C·D`) between two ordered sum-to-summand branches. -/
def SameRankBranch (a x b y : RankTuple) : Prop :=
  a 5 * y 5 = b 5 * x 5 ∧ a 4 * y 4 = b 4 * x 4 ∧
    rankSiteProd a * rankSiteProd y = rankSiteProd b * rankSiteProd x

/-- Aspect-independent branch-ratio equivalence of two rank-tuple pairs. -/
def BinaryPairRelated (F D : RankTuple × RankTuple) : Prop :=
  let a := rankAdd F.1 F.2
  let b := rankAdd D.1 D.2
  (SameRankBranch a F.1 b D.1 ∧ SameRankBranch a F.2 b D.2) ∨
    (SameRankBranch a F.1 b D.2 ∧ SameRankBranch a F.2 b D.1)

/-- Rectangular max-defect `G_2` of the `k`-th designated binary finalist pair at aspect `R`. -/
noncomputable def binaryFinalistGap (R : ℝ) (k : Fin 6) : ℝ :=
  tupleMaxGap R (binaryFinalists k).1 (binaryFinalists k).2

/-- Aspect parameter `t(R) = 2 / (R + √(1 + R²) - 1)` mapping `[1, ∞)` strictly
    decreasingly onto `(0, √2]`. -/
noncomputable def binaryAspectCoord (R : ℝ) : ℝ :=
  2 / (R + Real.sqrt (1 + R ^ 2) - 1)

/-- Inverse aspect map `R(t) = 2 (t + 1) / (t (t + 2))` mapping `(0, √2]` onto `[1, ∞)`. -/
noncomputable def binaryAspectInverse (t : ℝ) : ℝ :=
  2 * (t + 1) / (t * (t + 2))

/-- Designated binary finalist `k` has a strictly larger gap than all five other finalists at aspect `R`. -/
def BinaryUniqueWinner (R : ℝ) (k : Fin 6) : Prop :=
  ∀ j : Fin 6, j ≠ k → binaryFinalistGap R j < binaryFinalistGap R k

/-- Designated binary finalists `k₁` and `k₂` tie at aspect `R` and have
    strictly larger gaps than the remaining four finalists. -/
def BinaryTransitionTie (R : ℝ) (k₁ k₂ : Fin 6) : Prop :=
  binaryFinalistGap R k₁ = binaryFinalistGap R k₂ ∧
    ∀ j : Fin 6, j ≠ k₁ → j ≠ k₂ → binaryFinalistGap R j < binaryFinalistGap R k₁

/-! ## Rectangular spectral asymptotics parameters (`R > 1`) -/

/-- Linear center slope `2 / R` of the maximizing parameter `v(L)`. -/
noncomputable def rectAsympCenter (R : ℝ) : ℝ := 2 / R

/-- Leading score coefficient `α(R) = q(R) / R`. -/
noncomputable def rectAsympAlpha (R : ℝ) : ℝ := rectVertWeight R / R

/-- Limiting optimal-length shift `(W / R) log(q / S)`. -/
noncomputable def rectAsympShift (R : ℝ) : ℝ :=
  (R + 1) / R * Real.log (rectVertWeight R / (2 * rectSiteWeight R))

/-- Limiting centered score offset
    `W (α log α + (1 - α) log (1 - α)) + (if R ≤ 2 then S log 2 else 0)`. -/
noncomputable def rectAsympOffset (R : ℝ) : ℝ :=
  (R + 1) * (rectAsympAlpha R * Real.log (rectAsympAlpha R) +
      (1 - rectAsympAlpha R) * Real.log (1 - rectAsympAlpha R)) +
    (if R ≤ 2 then 2 * rectSiteWeight R * Real.log 2 else 0)

/-- Exponential decay rate governing quantitative localization for `R > 1`. -/
noncomputable def rectAsympSpeed (R : ℝ) : ℝ :=
  min (min 1 (rectAsympCenter R))
    (min (2 - rectAsympCenter R) (if R = 2 then 1 else |1 - rectAsympCenter R|))

/-- Explicit localization radius around `(2 / R) L`. -/
noncomputable def rectAsympBudget (R : ℝ) : ℝ :=
  2 * (R + 1) * Real.log 2 / min (rectVertWeight R) (2 * rectSiteWeight R) +
    |rectAsympShift R|

/-- Exponential error envelope `exp(budget(R) - speed(R) L)`. -/
noncomputable def rectAsympError (R L : ℝ) : ℝ :=
  Real.exp (rectAsympBudget R - rectAsympSpeed R * L)

/-- Sigmoid tilt ratio at parameter `v`. -/
noncomputable def rectAsympRatio (R L v : ℝ) : ℝ :=
  Real.exp ((R * v - 2 * L) / (R + 1)) / (1 + Real.exp ((R * v - 2 * L) / (R + 1)))

/-! ## Aspect `2 : 1` exact wire optimum, winning rank tuples, and witness arrays -/

/-- Softplus function `x ↦ log(1 + exp x)`. -/
noncomputable def softplus (x : ℝ) : ℝ :=
  Real.log (1 + Real.exp x)

/-- Exact `2:1`-rectangle wire-pair defect chart. -/
noncomputable def aspectTwoChart (a c b e : ℝ) : ℝ :=
  rectSiteWeight 2 * (softplus (a - b) + softplus (a - e) +
      softplus (c - e) + softplus (c - b)) +
    rectHorizWeight 2 * softplus (-(b + e)) +
    rectVertWeight 2 * softplus (a + c) -
    3 * softplus ((2 * (a + c) - (b + e)) / 3)

/-- Exact `2:1`-rectangle integer wire optimum `chart(L, log 2, L, L)`. -/
noncomputable def aspectTwoWireOptimum (L : ℝ) : ℝ :=
  aspectTwoChart L (Real.log 2) L L

/-- Full-matching rank tuple `(d, d, d, d, d², 1)`. -/
def aspectTwoFullTuple (d : ℕ) : RankTuple :=
  ![d, d, d, d, d ^ 2, 1]

/-- Top-side `d`-by-`2` wire rank tuple `(d, d, 2, 2, 1, 2d)`. -/
def aspectTwoHalfTupleTop (d : ℕ) : RankTuple :=
  ![d, d, 2, 2, 1, 2 * d]

/-- Bottom-side `2`-by-`d` wire rank tuple `(2, 2, d, d, 1, 2d)` (side symmetry). -/
def aspectTwoHalfTupleBot (d : ℕ) : RankTuple :=
  ![2, 2, d, d, 1, 2 * d]

/-- Ordered winning pair of integer six-cut rank tuples at aspect `2:1`. -/
def AspectTwoWinningOrdered (d : ℕ) (r s : RankTuple) : Prop :=
  (r = aspectTwoHalfTupleTop d ∨ r = aspectTwoHalfTupleBot d) ∧
    s = aspectTwoFullTuple d

/-- Unordered winning pair of integer six-cut rank tuples at aspect `2:1`
    (up to summand swap and top/bottom side symmetry). -/
def AspectTwoWinningPair (d : ℕ) (r s : RankTuple) : Prop :=
  AspectTwoWinningOrdered d r s ∨ AspectTwoWinningOrdered d s r

/-- Explicit attaining array realizing `(d, d, 2, 2, 1, 2d)` over any field `K`. -/
def aspectTwoHalfWire (K : Type) [Field K] (d : ℕ) : Array4 K :=
  pack (wireTensor K d 2)

/-- Explicit attaining array realizing `(d, d, d, d, d², 1)` over any field `K`. -/
def aspectTwoFullWire (K : Type) [Field K] (d : ℕ) : Array4 K :=
  pack (turnArray (wireTensor K d d))

/-! ## Paper 1 unit-square weights, `F(d)`, uniform transition, and the weighted functional -/

/-- Unit-square balanced two-cut weight `t = √2 - 1`. -/
noncomputable def squareBandWeight : ℝ := Real.sqrt 2 - 1

/-- Unit-square singleton weight `s = (1 - t) / 2 = 1 - √2 / 2`. -/
noncomputable def squareSiteWeight : ℝ := (1 - squareBandWeight) / 2

/-- Unit-square six-cut price `s(x₀ + x₁ + x₂ + x₃) + t(x₄ + x₅)`. -/
noncomputable def squarePrice (x : CutProfile) : ℝ :=
  squareSiteWeight * (x 0 + x 1 + x 2 + x 3) + squareBandWeight * (x 4 + x 5)

/-- Unit-square spectral rate `h(x) = exp(squarePrice x / 2)`. -/
noncomputable def squareRate (x : CutProfile) : ℝ :=
  Real.exp (squarePrice x / 2)

/-- Paper 1 support-curve parameters for the unit-square supremum `F(d)`. -/
noncomputable def squareZ (L : ℝ) : ℝ := Real.exp (L / 2)
noncomputable def squareEta (L : ℝ) : ℝ := squareZ L + 1 + 1 / squareZ L
noncomputable def squareM (L : ℝ) : ℝ := (Real.exp L + 1 / Real.exp L) / 2
noncomputable def squareD (L : ℝ) : ℝ := squareEta L + squareM L
noncomputable def squareX (L : ℝ) : ℝ := 2 * squareSiteWeight * squareD L / squareEta L
noncomputable def squareY (L : ℝ) : ℝ := squareBandWeight * squareD L

/-- Paper 1 unit-square spectral supremum `4 s log X + 2 t log Y` as a function of `L = log d`. -/
noncomputable def squareBound (L : ℝ) : ℝ :=
  4 * squareSiteWeight * Real.log (squareX L) + 2 * squareBandWeight * Real.log (squareY L)

/-- Paper 1 exact unit-square supremum `F(d)` at local dimension cap `d`. -/
noncomputable def squareSupremum (d : ℕ) : ℝ :=
  squareBound (Real.log (d : ℝ))

/-- Log of positively weighted aggregate flattening ranks `log(∑_j u_j r_{ij})`. -/
noncomputable def weightedSquareProfile {K : Type} [Field K] {m : ℕ}
    (T : Fin m → Array4 K) (u : Fin m → ℝ) : CutProfile :=
  fun i => Real.log (∑ j : Fin m, u j * (flatteningRanks (T j) i : ℝ))

/-- Weighted unit-square spectral functional `E_weighted(T, u)`:
    `∑_i w_i log(∑_j u_j r_{ij}) - 2 log(∑_j u_j h_j)`. -/
noncomputable def E_weighted {K : Type} [Field K] {m : ℕ}
    (T : Fin m → Array4 K) (u : Fin m → ℝ) : ℝ :=
  squarePrice (weightedSquareProfile T u) -
    2 * Real.log (∑ j : Fin m, u j * squareRate (logProfile (T j)))

/-- Uniform (equal-weight) `m`-input unit-square spectral defect. -/
noncomputable def E_uniform {K : Type} [Field K] {m : ℕ} (T : Fin m → Array4 K) : ℝ :=
  E_weighted T (fun _ => (1 : ℝ))

/-- Uniform `m`-input unit-square max-defect normalized by `- 2 log m`. -/
noncomputable def G_uniform_norm {K : Type} [Field K] {m : ℕ} (hm : 0 < m)
    (T : Fin m → Array4 K) : ℝ :=
  squarePrice (weightedSquareProfile T (fun _ => (1 : ℝ))) -
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
      (fun j => squarePrice (logProfile (T j))) -
    2 * Real.log (m : ℝ)

/-- Balanced even-multiplicity full-matching benchmark `2 (√2 - 1) log((d² + 1) / (2 d))`. -/
noncomputable def squareEvenBenchmark (d : ℕ) : ℝ :=
  2 * squareBandWeight * Real.log (((d : ℝ) ^ 2 + 1) / (2 * (d : ℝ)))

/-- Full vertical-matching rank tuple `(d, d, d, d, 1, d²)`. -/
def squareFullVertTuple (d : ℕ) : RankTuple :=
  ![d, d, d, d, 1, d ^ 2]

/-- Full horizontal-matching rank tuple `(d, d, d, d, d², 1)`. -/
def squareFullHorizTuple (d : ℕ) : RankTuple :=
  ![d, d, d, d, d ^ 2, 1]

/-- Exact `50/50` split of `m` inputs between the two full-matching rank profiles
    `(d, d, d, d, 1, d²)` and `(d, d, d, d, d², 1)`. -/
def BalancedFullMatchings {K : Type} [Field K] (d : ℕ) {m : ℕ} (T : Fin m → Array4 K) : Prop :=
  ∃ s : Finset (Fin m),
    2 * s.card = m ∧
    (∀ j ∈ s, flatteningRanks (T j) = squareFullVertTuple d) ∧
    (∀ j ∉ s, flatteningRanks (T j) = squareFullHorizTuple d)

/-- Weight vector `u` takes at most two distinct positive real values. -/
def AtMostTwoPosWeights {m : ℕ} (u : Fin m → ℝ) : Prop :=
  ∃ w₁ w₂ : ℝ, 0 < w₁ ∧ 0 < w₂ ∧ ∀ j : Fin m, u j = w₁ ∨ u j = w₂

/-- Every pairwise ratio `u i / u j` of the weight vector `u` is rational. -/
def RationalWeightRatios {m : ℕ} (u : Fin m → ℝ) : Prop :=
  ∀ i j : Fin m, ∃ q : ℚ, u i / u j = (q : ℝ)

end Spec
