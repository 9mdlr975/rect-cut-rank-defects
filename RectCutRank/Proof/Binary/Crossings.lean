import RectCutRank.Proof.Binary.Phases
import RectCutRank.Proof.Binary.Finalists

namespace Proof.Binary.Diagram

open Spec Real Set

/-- Winner and tie on the quadratic scale. The index order in a tie is the
one seen when increasing the aspect ratio and hence decreasing the parameter. -/
def Win (t : ℝ) (i : Fin 6) :=
  ∀ j, j ≠ i → value t (entry j) < value t (entry i)

def Tie (t : ℝ) (i j : Fin 6) :=
  value t (entry i) = value t (entry j) ∧
    ∀ k, k ≠ i → k ≠ j → value t (entry k) < value t (entry i)

private theorem factor_pos {R : ℝ} (h : 1 ≤ R) : 0 < (√(1+R^2)-1)/2 := by
  have p : 1 < √(1+R^2) :=
    (Real.lt_sqrt (by norm_num)).mpr (by nlinarith only [h])
  exact half_pos (sub_pos.mpr p)

theorem Win.lift {R : ℝ} (h : 1 ≤ R) {i} (w : Win (binaryAspectCoord R) i) :
    BinaryUniqueWinner R i := by
  intro j ne
  rw [scaled h,scaled h]
  exact mul_lt_mul_of_pos_left (w j ne) (factor_pos h)

theorem Tie.lift {R : ℝ} (h : 1 ≤ R) {i j} (w : Tie (binaryAspectCoord R) i j) :
    BinaryTransitionTie R i j := by
  constructor
  · rw [scaled h,scaled h,w.1]
  intro k ki kj
  rw [scaled h,scaled h]
  exact mul_lt_mul_of_pos_left (w.2 k ki kj) (factor_pos h)

def Stable (u v : ℝ) (i : Fin 6) := ∀ t ∈ Icc u v, Win t i

def Crossing (u v : ℝ) (i j : Fin 6) :=
  ∃ τ ∈ Ioo u v, (∀ t ∈ Ico u τ, Win t i) ∧ Tie τ j i ∧ (∀ t ∈ Ioc τ v, Win t j)

theorem stable (l r : Node) (i : Fin 6) (h : (l,r,entry i,entry i) ∈ cells) :
    Stable (atNode l) (atNode r) i := by
  obtain ⟨_,_,_,beat,_⟩ := Switch.phases _ h
  intro t ht j ne
  have n := entry_inj.ne ne
  exact (beat t ht _ (member j) n n).trans_eq (max_self _)

theorem crossing (l r : Node) (i j : Fin 6) (ne : i ≠ j)
    (h : (l,r,entry i,entry j) ∈ cells) : Crossing (atNode l) (atNode r) i j := by
  obtain ⟨_,_,_,beat,cp⟩ := Switch.phases _ h
  obtain ⟨τ,p,law⟩ := cp.resolve_left (entry_inj.ne ne)
  refine ⟨τ,p,?_,?_,?_⟩
  · intro t ht k ki
    have inCell : t ∈ Icc (atNode l) (atNode r) := ⟨ht.1,(ht.2.trans p.2).le⟩
    have best := (law t inCell).2.1.mpr ht.2
    by_cases kj : k = j
    · exact kj.symm ▸ best
    exact (beat t inCell _ (member k) (entry_inj.ne ki) (entry_inj.ne kj)).trans_eq
      (max_eq_left best.le)
  · have inCell : τ ∈ Icc (atNode l) (atNode r) := ⟨p.1.le,p.2.le⟩
    have eq := (law τ inCell).1.mpr rfl
    refine ⟨eq.symm,fun k kj ki => ?_⟩
    exact (beat τ inCell _ (member k) (entry_inj.ne ki) (entry_inj.ne kj)).trans_eq
      (max_eq_right eq.le)
  intro t ht k kj
  have inCell : t ∈ Icc (atNode l) (atNode r) := ⟨(p.1.trans ht.1).le,ht.2⟩
  have best := (law t inCell).2.2.mpr ht.1
  by_cases ki : k = i
  · exact ki.symm ▸ best
  exact (beat t inCell _ (member k) (entry_inj.ne ki) (entry_inj.ne kj)).trans_eq
    (max_eq_right best.le)

end Proof.Binary.Diagram
