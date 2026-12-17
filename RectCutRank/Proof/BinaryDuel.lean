import RectCutRank.Proof.Binary.Catalogue
import RectCutRank.Proof.Binary.Separation

namespace Proof.Binary.Duel

open Ranks Spec Real

theorem geometric_price {r : RankTuple} (h : ∀ i, 0 < r i) :
    rectPrice (4/3) (tupleLogProfile r) = score (shapeOf r) := by
  rw [separation.1]
  · rfl
  change 0 < r 0 * r 1 * r 2 * r 3 * r 4 * r 5 ^ 2
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (h 0) (h 1))
    (h 2)) (h 3)) (h 4)) (Nat.pow_pos (h 5))

variable {K : Type} [Field K] {X Y : Array4 K}

theorem defects (hx : ValidArray 2 X) (hy : ValidArray 2 Y) :
    G_2_array (4/3) X Y = gap (shapeOf (flatteningRanks X)) (shapeOf (flatteningRanks Y)) ∧
    E_2_array (4/3) X Y = excess (shapeOf (flatteningRanks X)) (shapeOf (flatteningRanks Y)) := by
  have hxy : ∀ i, 0 < rankAdd (flatteningRanks X) (flatteningRanks Y) i :=
    fun i => Nat.add_pos_left (rankPos hx i) _
  have prices (T : Array4 K) (ht : ValidArray 2 T) :
      rectPrice (4/3) (logProfile T) = score (shapeOf (flatteningRanks T)) :=
    geometric_price (rankPos ht)
  have sum : rectPrice (4/3) (logProfile (combine X Y)) =
      score (add (shapeOf (flatteningRanks X)) (shapeOf (flatteningRanks Y))) := by
    change rectPrice (4/3) (tupleLogProfile (flatteningRanks (combine X Y))) = _
    rw [combine_eq,geometric_price hxy,shape_add]
  unfold G_2_array E_2_array
  rw [prices X hx,prices Y hy,sum,show (4/3:ℝ)+1 = 7/3 by norm_num]
  exact ⟨rfl,rfl⟩

theorem spectral : excess P Q = fourThirdsSpectralOptimum := by
  have rt (x : ℕ) (h : 0 < x) :
      exp (log (x:ℝ)/3/(7/3)) = (x:ℝ) ^ ((1:ℝ)/7) := by
    rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr h)]
    congr 1
    ring
  unfold excess rate score
  rw [show volume (add P Q) = 32000 from rfl,show volume P = 256 from rfl,
    show volume Q = 64 from rfl,rt 256 (by decide),rt 64 (by decide)]
  unfold fourThirdsSpectralOptimum
  push_cast
  rfl

theorem pair (r s a b : RankTuple) :
    UnorderedRankPair r s a b ↔ PairOf (shapeOf r) (shapeOf s) (shapeOf a) (shapeOf b) := by
  simp only [UnorderedRankPair,PairOf,shape_inj]

theorem runner_up :
    gap (1,1,2,2,1,2) (2,2,1,1,1,2) = log 162 / 3 := by
  change log ((2592:ℕ):ℝ)/3 - max (log ((16:ℕ):ℝ)/3) (log ((16:ℕ):ℝ)/3) = _
  push_cast
  rw [max_self,show (2592:ℝ) = 162*16 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  ring

end Proof.Binary.Duel

namespace Proof

open Spec Binary Binary.Duel Ranks

theorem FourThirdsBinaryDuel : Spec.FourThirdsBinaryDuel := by
  intro K _
  obtain ⟨_,hp,hq,hz,allPairs⟩ := separation
  have solve (X Y : Array4 K) (hx : ValidArray 2 X) (hy : ValidArray 2 Y) :=
    allPairs _ (listed hx) _ (listed hy)
  obtain ⟨X,hx,x⟩ := realize K hp
  obtain ⟨Y,hy,y⟩ := realize K hq
  obtain ⟨Z',hz',z⟩ := realize K hz
  refine ⟨?_,⟨X,Z',hx,hz',shape_inj.mp x,shape_inj.mp z,?_⟩,?_,
    ⟨X,Y,hx,hy,shape_inj.mp x,shape_inj.mp y,?_⟩⟩
  · intro U V hu hv
    rw [(defects hu hv).1,(defects hu hv).2,← spectral,pair,pair]
    exact solve U V hu hv
  · rw [(defects hx hz').1]
    exact (solve _ _ hx hz').2.1.mpr (.inl ⟨x,z⟩)
  · obtain ⟨A,ha,a⟩ := realize K (show (1,1,2,2,1,2) ∈ catalogue by decide)
    obtain ⟨B,hb,b⟩ := realize K (show (2,2,1,1,1,2) ∈ catalogue by decide)
    refine ⟨A,B,ha,hb,?_,?_⟩
    · rw [pair,a,b]
      rintro (⟨h,_⟩|⟨h,_⟩) <;>
        exact (by decide : (1:ℕ) ≠ 2) (congrArg Prod.fst h)
    rw [(defects ha hb).1,a,b]
    exact runner_up
  rw [(defects hx hy).2,x,y,spectral]

end Proof
