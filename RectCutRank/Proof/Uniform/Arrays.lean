import RectCutRank.Proof.Uniform.Data
import RectCutRank.Proof.Binary.Data

namespace Proof.Uniform

open Spec Real Ranks
open Proof.Aspect (Shape Fits)

variable {K : Type} [Field K] {d m : ℕ}

noncomputable def shapes (T : Fin m → Array4 K) : Fin m → Shape :=
  fun i => shapeOf (flatteningRanks (T i))

theorem shape_fits {T : Fin m → Array4 K} (h : ∀ j, ValidArray d (T j)) :
    ∀ j, Fits d (shapes T j) := fun j => fits (h j)

/-- The product price applies equally to each block and to the rank sum. -/
theorem price_eq (r : RankTuple) (h : ∀ i, 0 < r i) :
    squarePrice (tupleLogProfile r) = price (shapeOf r) := by
  have p (i) : 0 < (r i : ℝ) := Nat.cast_pos.mpr (h i)
  have p₀ := p 0
  have p₁ := p 1
  have p₂ := p 2
  have p₃ := p 3
  change squarePrice (tupleLogProfile r) =
    s * log ((r 0 * r 1 * r 2 * r 3 : ℕ) : ℝ) + t * log ((r 4 * r 5 : ℕ) : ℝ)
  push_cast
  rw [Real.log_mul (by positivity) p₃.ne',Real.log_mul (by positivity) p₂.ne',
      Real.log_mul p₀.ne' p₁.ne',Real.log_mul (p 4).ne' (p 5).ne']
  rfl

theorem prices [NeZero m] {T : Fin m → Array4 K} (h : ∀ j, ValidArray d (T j)) :
    squarePrice (weightedSquareProfile T (fun _ => 1)) = price (pack (shapes T)) ∧
    (fun j => squarePrice (logProfile (T j))) = fun j => price (shapes T j) := by
  let r : RankTuple := fun i => ∑ j, flatteningRanks (T j) i
  have p (i) : 0 < r i :=
    Finset.sum_pos (fun j _ => rankPos (h j) i) Finset.univ_nonempty
  have eq : weightedSquareProfile T (fun _ => 1) = tupleLogProfile r := by
    funext i
    simp only [weightedSquareProfile,tupleLogProfile,r,one_mul,Nat.cast_sum]
  rw [eq,price_eq r p]
  exact ⟨rfl,funext fun j => price_eq _ (rankPos (h j))⟩

theorem spectral_eq [NeZero m] {T : Fin m → Array4 K} (h : ∀ j, ValidArray d (T j)) :
    E_uniform T = spectral (shapes T) := by
  have each (j) : squareRate (logProfile (T j)) = rate (shapes T j) :=
    congrArg (fun x => exp (x/2)) (congrFun (prices h).2 j)
  unfold E_uniform E_weighted
  rw [(prices h).1]
  simp only [one_mul,each]
  rfl

theorem excess_eq [NeZero m] (hm : 0 < m) {T : Fin m → Array4 K} (h : ∀ j, ValidArray d (T j)) :
    G_uniform_norm hm T = excess (shapes T) := by
  unfold G_uniform_norm
  rw [(prices h).1,(prices h).2]
  rfl

theorem balanced_iff (hd : 2 ≤ d) (T : Fin m → Array4 K) :
    Balanced d (shapes T) ↔ BalancedFullMatchings d T := by
  have p (j) : shapes T j = P d ↔ flatteningRanks (T j) = squareFullVertTuple d := by
    rw [← Binary.shape_inj,squareFullVertTuple,pow_two]
    rfl
  have q (j) : shapes T j = Q d ↔ flatteningRanks (T j) = squareFullHorizTuple d := by
    rw [← Binary.shape_inj,squareFullHorizTuple,pow_two]
    rfl
  have diff : Q d ≠ P d := by
    have ge : 1 < d*d := (show 1 < 2*2 by decide).trans_le (Nat.mul_le_mul hd hd)
    exact fun e => ge.ne' (congrArg (fun x : Shape => x.2.2.2.2.1) e)
  let S := Finset.univ.filter fun j => shapes T j = P d
  have hS (j) : j ∈ S ↔ shapes T j = P d := by simp [S]
  constructor
  · rintro ⟨pure,n⟩
    exact ⟨S,n,fun j hj => (p j).mp ((hS j).mp hj),
      fun j hj => (q j).mp ((pure j).resolve_left (mt (hS j).mpr hj))⟩
  rintro ⟨s,n,l,r⟩
  have eq : S = s := by
    ext j
    rw [hS]
    exact ⟨fun e => Classical.byContradiction fun hj => diff (((q j).mpr (r j hj)).symm.trans e),
      fun hj => (p j).mpr (l j hj)⟩
  refine ⟨fun j => ?_,?_⟩
  · by_cases hj : j ∈ s
    · exact .inl ((p j).mpr (l j hj))
    exact .inr ((q j).mpr (r j hj))
  change 2*S.card = m
  rw [eq,n]

/-- Each of the four shapes is realized by a wire tensor over the given field. -/
theorem realize (K : Type) [Field K] (hd : 0 < d) {x : Shape}
    (hx : x = P d ∨ x = Q d ∨ x = side₀ d ∨ x = side₁ d) :
    ∃ T : Array4 K, ValidArray d T ∧ shapeOf (flatteningRanks T) = x := by
  rcases hx with rfl|rfl|rfl|rfl
  · refine ⟨_,(wire K d d d hd hd le_rfl le_rfl).1,?_⟩
    change shapeOf (rawRanks (wireTensor K d d)) = _
    rw [wireRanks K d d hd hd]
    rfl
  · refine ⟨_,(wire K d d d hd hd le_rfl le_rfl).2,?_⟩
    change shapeOf (rawRanks (turnArray (wireTensor K d d))) = _
    rw [rotatedRanks K d d hd hd]
    rfl
  · refine ⟨_,(wire K d d 1 hd (by decide) le_rfl hd).1,?_⟩
    change shapeOf (rawRanks (wireTensor K d 1)) = _
    rw [wireRanks K d 1 hd (by decide),Nat.mul_one]
    rfl
  refine ⟨_,(wire K d 1 d (by decide) hd hd le_rfl).1,?_⟩
  change shapeOf (rawRanks (wireTensor K 1 d)) = _
  rw [wireRanks K 1 d (by decide) hd,Nat.one_mul]
  rfl

theorem realize_family (K : Type) [Field K] (hd : 0 < d) [NeZero m] {X : Fin m → Shape}
    (hx : ∀ j, X j = P d ∨ X j = Q d ∨ X j = side₀ d ∨ X j = side₁ d) :
    ∃ T : Fin m → Array4 K, (∀ j, ValidArray d (T j)) ∧ E_uniform T = spectral X := by
  choose T ht e using fun j => realize K hd (hx j)
  have eq : shapes T = X := funext e
  exact ⟨T,ht,(spectral_eq ht).trans (congrArg spectral eq)⟩

end Proof.Uniform
