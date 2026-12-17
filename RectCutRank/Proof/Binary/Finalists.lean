import RectCutRank.Proof.Binary.Catalogue
import RectCutRank.Proof.Binary.Envelope
import RectCutRank.Proof.Binary.Coordinate

namespace Proof.Binary.Diagram

open Spec Ranks Envelope Real

def pairOf (D : RankTuple × RankTuple) : Duel := (shapeOf D.1, shapeOf D.2)
def entry (i : Fin 6) : Duel := pairOf (binaryFinalists i)

theorem member : ∀ i, entry i ∈ finalists := by decide +kernel

theorem entry_inj : Function.Injective entry := by
  let key (D : Duel) : Fin 6 :=
    if vertical D.1 = 4 then
      if horizontal D.2 = 3 then 1 else if vertical D.2 = 2 then 3 else 0
    else if vertical D.2 = 2 then 2 else if horizontal D.1 = 2 then 4 else 5
  have inv : Function.LeftInverse key entry := by
    intro i
    fin_cases i <;> rfl
  exact inv.injective

theorem index_of {D : Duel} (h : D ∈ finalists) : ∃ i, entry i = D := by
  simp only [finalists,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩
  · exact ⟨4,rfl⟩
  exact ⟨5,rfl⟩

theorem related_iff (F D : RankTuple × RankTuple) :
    related (pairOf F) (pairOf D) = true ↔ BinaryPairRelated F D := by
  have branch (a x b y : RankTuple) :
      sameBranch (shapeOf a) (shapeOf x) (shapeOf b) (shapeOf y) = true ↔
      SameRankBranch a x b y := by
    simp only [sameBranch,Bool.and_eq_true,decide_eq_true_eq,and_assoc]
    rfl
  simp only [related,pairOf,Bool.or_eq_true,Bool.and_eq_true,← shape_add,branch]
  rfl

theorem price_eq (R : ℝ) (r : RankTuple) (hr : ∀ i, 0 < r i) :
    rectPrice R (tupleLogProfile r) = cost R (shapeOf r) := by
  have p (i) : 0 < (r i : ℝ) := Nat.cast_pos.mpr (hr i)
  have h : log (siteProd (shapeOf r) : ℝ) =
      log (r 0) + log (r 1) + log (r 2) + log (r 3) := by
    have p₀ := p 0
    have p₁ := p 1
    have p₂ := p 2
    have p₃ := p 3
    change log ((r 0 * r 1 * r 2 * r 3 : ℕ) : ℝ) = _
    push_cast
    rw [Real.log_mul (by positivity) p₃.ne',Real.log_mul (by positivity) p₂.ne',
      Real.log_mul p₀.ne' p₁.ne']
  rw [cost,h]
  rfl

variable {K : Type} [Field K]

theorem array_gap {X Y : Array4 K} (R : ℝ) (hx : ValidArray 2 X) (hy : ValidArray 2 Y) :
    G_2_array R X Y = gap R (pairOf (flatteningRanks X,flatteningRanks Y)) := by
  have p : ∀ i, 0 < rankAdd (flatteningRanks X) (flatteningRanks Y) i :=
    fun i => Nat.add_pos_left (rankPos hx i) _
  rw [gap_eq,tupleMaxGap,price_eq _ _ p,price_eq _ _ (rankPos hx),price_eq _ _ (rankPos hy)]
  rfl

theorem witnesses (K : Type) [Field K] (i : Fin 6) :
    ∃ X Y : Array4 K, ValidArray 2 X ∧ ValidArray 2 Y ∧
      flatteningRanks X = (binaryFinalists i).1 ∧ flatteningRanks Y = (binaryFinalists i).2 ∧
      ∀ R : ℝ, 1 ≤ R → G_2_array R X Y = binaryFinalistGap R i := by
  obtain ⟨a,b⟩ := envelope.1 _ (member i)
  obtain ⟨X,hx,x⟩ := realize K a
  obtain ⟨Y,hy,y⟩ := realize K b
  have e : flatteningRanks X = (binaryFinalists i).1 := shape_inj.mp x
  have f : flatteningRanks Y = (binaryFinalists i).2 := shape_inj.mp y
  refine ⟨X,Y,hx,hy,e,f,fun R _ => ?_⟩
  rw [gap_eq,e,f]
  rfl

theorem finalist (R : ℝ) (hr : 1 ≤ R) (i : Fin 6) :
    binaryFinalistGap R i = gap R (entry i) := by
  obtain ⟨X,Y,hx,hy,x,y,g⟩ := witnesses ℚ i
  rw [← g R hr,array_gap R hx hy,x,y]
  rfl

theorem envelope_arrays (R : ℝ) (hr : 1 ≤ R) (X Y : Array4 K)
    (hx : ValidArray 2 X) (hy : ValidArray 2 Y) :
    (∀ i : Fin 6, BinaryPairRelated (binaryFinalists i) (flatteningRanks X,flatteningRanks Y) →
      G_2_array R X Y = binaryFinalistGap R i) ∧
    (∃ i : Fin 6, BinaryPairRelated (binaryFinalists i) (flatteningRanks X,flatteningRanks Y) ∨
      G_2_array R X Y < binaryFinalistGap R i) := by
  obtain ⟨eq,D,hD,better⟩ := envelope.2 R hr _ (listed hx) _ (listed hy)
  obtain ⟨i,rfl⟩ := index_of hD
  rw [array_gap R hx hy]
  constructor
  · intro j hj
    rw [finalist R hr]
    exact eq (entry j) (member j) ((related_iff (binaryFinalists j) (flatteningRanks X,flatteningRanks Y)).mpr hj)
  refine ⟨i,?_⟩
  rw [← related_iff,finalist R hr]
  exact better

theorem scaled {R : ℝ} (h : 1 ≤ R) (i : Fin 6) :
    binaryFinalistGap R i = (√(1+R^2)-1)/2 * value (binaryAspectCoord R) (entry i) := by
  rw [finalist R h,← coord_eq h]
  exact (forward R h).2 _

end Proof.Binary.Diagram
