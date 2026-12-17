import RectCutRank.Proof.Binary.Data

namespace Proof.Binary

open Spec Matrix Ranks
open Proof.Aspect (Shape)

/-- Boolean matrices give field-independent witnesses. Lower triangular pivot
submatrices certify the lower bound and repeated rows certify the upper bound. -/
noncomputable def profile {K : Type} [Field K] (X : Fin 2 → Fin 2 → Fin 2 → Fin 2 → K) :=
  shapeOf (rawRanks X)

abbrev Bit := Fin 2
abbrev Box (K : Type) := Bit → Bit → Bit → Bit → K

def pattern (n : ℕ) : Box Bool := fun a b c d =>
  n.testBit (8*a.val+4*b.val+2*c.val+d.val)

def val (K : Type) [Field K] (z : Bool) : K := if z then 1 else 0

def sample (K : Type) [Field K] (n : ℕ) : Box K :=
  fun a b c d => val K (pattern n a b c d)

abbrev Pivots {m n : Type} (M : Matrix m n Bool) {r : ℕ}
    (R : Fin r → m) (C : Fin r → n) : Prop :=
  (∀ i, (∀ j, M i j = false) ∨ ∃ k, ∀ j, M i j = M (R k) j) ∧
  (∀ i, M (R i) (C i) = true) ∧
  (∀ i j, i < j → M (R i) (C j) = false)

variable (K : Type) [Field K]

theorem check {m n : Type} [Fintype m] [Fintype n] (M : Matrix m n Bool)
    (r : ℕ) (R : Fin r → m) (C : Fin r → n) (h : Pivots M R C) :
    (M.map (val K)).rank = r := by
  obtain ⟨covers,diag,tri⟩ := h
  let A := M.map (val K)
  let B := A.submatrix R C
  have lt : B.IsLowerTriangular := by
    intro i j ij
    change val K (M (R i) (C j)) = 0
    rw [tri i j ij]
    rfl
  have unit : ∀ i, B.diag i ≠ 0 := by
    intro i
    change val K (M (R i) (C i)) ≠ 0
    rw [diag]
    exact one_ne_zero
  have low := B.rank_mul_eq_right_of_isLowerTriangular (1 : Matrix (Fin r) (Fin r) K) lt unit
  rw [Matrix.mul_one, Matrix.rank_one, Fintype.card_fin] at low
  refine le_antisymm ?_ (low.ge.trans (A.rank_submatrix_le R C))
  have up : A.rank ≤ (A.submatrix R id).rank := by
    rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
    apply Submodule.finrank_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rcases covers i with z | ⟨k,w⟩
    · have hz : A.row i = 0 := by
        funext j
        change val K (M i j) = 0
        rw [z j]
        rfl
      rw [hz]
      exact Submodule.zero_mem _
    · apply Submodule.subset_span
      refine ⟨k,?_⟩
      funext j
      exact congrArg (val K) (w j).symm
  exact up.trans ((A.submatrix R id).rank_le_card_height.trans_eq (Fintype.card_fin r))

theorem profileOf (tag a b c d u v : ℕ)
    (e0 : ((oneCut (pattern tag)).map (val K)).rank = a)
    (e1 : ((oneCut (turnArray (pattern tag))).map (val K)).rank = b)
    (e2 : ((oneCut (turnArray (turnArray (pattern tag)))).map (val K)).rank = c)
    (e3 : ((oneCut (turnArray (turnArray (turnArray (pattern tag))))).map (val K)).rank = d)
    (e4 : ((twoCut (pattern tag)).map (val K)).rank = u)
    (e5 : ((twoCut (turnArray (pattern tag))).map (val K)).rank = v) :
    profile (sample K tag) = (a,b,c,d,u,v) := by
  exact congrArg₂ Prod.mk e0 (congrArg₂ Prod.mk e1 (congrArg₂ Prod.mk e2
    (congrArg₂ Prod.mk e3 (congrArg₂ Prod.mk e4 e5))))

end Proof.Binary
