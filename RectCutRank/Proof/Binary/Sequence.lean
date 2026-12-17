import RectCutRank.Proof.Binary.Crossings

namespace Proof.Binary.Diagram

open Spec Set Real

/- The five constant cells and seven crossing cells cover the entire coordinate
interval. Each closed cell endpoint belongs to its adjacent winning range. -/
theorem sequence :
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
        (t < τ₁ → BinaryUniqueWinner R 2)) := by
  have s2 : Stable 0 (1/2) 2 := by
    have h := stable (0, 1) (1, 2) 2 (List.get_mem cells ⟨0,by decide⟩)
    norm_num [atNode] at h
    exact h
  have x1 : Crossing (1/2) (3/5) 2 5 := by
    have h := crossing (1, 2) (3, 5) 2 5 (by decide) (List.get_mem cells ⟨1,by decide⟩)
    norm_num [atNode] at h
    exact h
  have s5 : Stable (3/5) (2/3) 5 := by
    have h := stable (3, 5) (2, 3) 5 (List.get_mem cells ⟨2,by decide⟩)
    norm_num [atNode] at h
    exact h
  have x2 : Crossing (2/3) (7/10) 5 4 := by
    have h := crossing (2, 3) (7, 10) 5 4 (by decide) (List.get_mem cells ⟨3,by decide⟩)
    norm_num [atNode] at h
    exact h
  have s4 : Stable (7/10) (3/4) 4 := by
    have h := stable (7, 10) (3, 4) 4 (List.get_mem cells ⟨4,by decide⟩)
    norm_num [atNode] at h
    exact h
  have x3 : Crossing (3/4) (4/5) 4 2 := by
    have h := crossing (3, 4) (4, 5) 4 2 (by decide) (List.get_mem cells ⟨5,by decide⟩)
    norm_num [atNode] at h
    exact h
  have x4 : Crossing (4/5) 1 2 3 := by
    have h := crossing (4, 5) (1, 1) 2 3 (by decide) (List.get_mem cells ⟨6,by decide⟩)
    norm_num [atNode] at h
    exact h
  have x5 : Crossing 1 (12/11) 3 2 := by
    have h := crossing (1, 1) (12, 11) 3 2 (by decide) (List.get_mem cells ⟨7,by decide⟩)
    norm_num [atNode] at h
    exact h
  have x6 : Crossing (12/11) (10/9) 2 1 := by
    have h := crossing (12, 11) (10, 9) 2 1 (by decide) (List.get_mem cells ⟨8,by decide⟩)
    norm_num [atNode] at h
    exact h
  have s1 : Stable (10/9) (23/20) 1 := by
    have h := stable (10, 9) (23, 20) 1 (List.get_mem cells ⟨9,by decide⟩)
    norm_num [atNode] at h
    exact h
  have x7 : Crossing (23/20) (15/13) 1 0 := by
    have h := crossing (23, 20) (15, 13) 1 0 (by decide) (List.get_mem cells ⟨10,by decide⟩)
    norm_num [atNode] at h
    exact h
  have s0 : Stable (15/13) (3/2) 0 := by
    have h := stable (15, 13) (3, 2) 0 (List.get_mem cells ⟨11,by decide⟩)
    norm_num [atNode] at h
    exact h
  obtain ⟨τ1,p1,left1,tie1,right1⟩ := x1
  obtain ⟨τ2,p2,left2,tie2,right2⟩ := x2
  obtain ⟨τ3,p3,left3,tie3,right3⟩ := x3
  obtain ⟨τ4,p4,left4,tie4,right4⟩ := x4
  obtain ⟨τ5,p5,left5,tie5,right5⟩ := x5
  obtain ⟨τ6,p6,left6,tie6,right6⟩ := x6
  obtain ⟨τ7,p7,left7,tie7,right7⟩ := x7
  refine ⟨τ1,τ2,τ3,τ4,τ5,τ6,τ7,p1,p2,p3,p4,p5,p6,p7,?_⟩
  intro R hr
  let t := binaryAspectCoord R
  have mem : t ∈ Ioc 0 (√2) := (coord_forward R hr).1
  have top : t ≤ 3/2 :=
    mem.2.trans ((Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩))
  have atTie {τ : ℝ} {i j : Fin 6} (z : Tie τ i j) (h : t = τ) :
      BinaryTransitionTie R i j := by
    apply Tie.lift hr
    change Tie t i j
    rw [h]
    exact z
  refine ⟨?_,atTie tie7,?_,atTie tie6,?_,atTie tie5,?_,atTie tie4,?_,atTie tie3,?_,atTie tie2,
    ?_,atTie tie1,?_⟩
  · intro h
    apply Win.lift hr
    rcases le_total t (15/13) with a|a
    · exact right7 _ ⟨h,a⟩
    exact s0 _ ⟨a,top⟩
  · rintro ⟨l,r⟩
    apply Win.lift hr
    rcases le_total t (10/9) with a|a
    · exact right6 _ ⟨l,a⟩
    rcases le_total t (23/20) with b|b
    · exact s1 _ ⟨a,b⟩
    exact left7 _ ⟨b,r⟩
  · rintro ⟨l,r⟩
    apply Win.lift hr
    rcases le_total t (12/11) with a|a
    · exact right5 _ ⟨l,a⟩
    exact left6 _ ⟨a,r⟩
  · rintro ⟨l,r⟩
    apply Win.lift hr
    rcases le_total t 1 with a|a
    · exact right4 _ ⟨l,a⟩
    exact left5 _ ⟨a,r⟩
  · rintro ⟨l,r⟩
    apply Win.lift hr
    rcases le_total t (4/5) with a|a
    · exact right3 _ ⟨l,a⟩
    exact left4 _ ⟨a,r⟩
  · rintro ⟨l,r⟩
    apply Win.lift hr
    rcases le_total t (7/10) with a|a
    · exact right2 _ ⟨l,a⟩
    rcases le_total t (3/4) with b|b
    · exact s4 _ ⟨a,b⟩
    exact left3 _ ⟨b,r⟩
  · rintro ⟨l,r⟩
    apply Win.lift hr
    rcases le_total t (3/5) with a|a
    · exact right1 _ ⟨l,a⟩
    rcases le_total t (2/3) with b|b
    · exact s5 _ ⟨a,b⟩
    exact left2 _ ⟨b,r⟩
  intro h
  apply Win.lift hr
  rcases le_total t (1/2) with a|a
  · exact s2 _ ⟨mem.1.le,a⟩
  exact left1 _ ⟨a,h⟩

end Proof.Binary.Diagram
