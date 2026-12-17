import RectCutRank.Proof.Uniform.Arrays
import RectCutRank.Proof.Uniform.Small
import RectCutRank.Proof.Uniform.Reversal

namespace Proof

open Spec Proof.Uniform

theorem EvenSquareDimensionSixTransition : Spec.EvenSquareDimensionSixTransition := by
  intro K _
  constructor
  · intro d small large m hm
    let _ : NeZero m := ⟨hm.ne'⟩
    obtain ⟨bound,even⟩ := small_optimum d small large m
    constructor
    · intro T ht
      rw [spectral_eq ht,excess_eq hm ht,← balanced_iff small]
      exact bound _ (shape_fits ht)
    constructor
    · rintro ⟨T,ht,eq⟩
      exact even.mp ⟨_,shape_fits ht,(spectral_eq ht).symm.trans eq⟩
    intro h
    obtain ⟨X,hx,eq⟩ := even.mpr h
    have pure := ((bound X hx).2.2.1.mp eq).1
    obtain ⟨T,ht,price⟩ := realize_family K (d := d) (X := X) (by omega)
      (fun j => (pure j).imp_right Or.inl)
    exact ⟨T,ht,price.trans eq⟩
  intro d m even hyp
  obtain ⟨k,hk⟩ := even
  let n := k - 1
  have hn : (6 ≤ d ∧ 2 ≤ n) ∨ (7 ≤ d ∧ 1 ≤ n) := by unfold n; omega
  have len : m = n+n+2 := by omega
  rw [len]
  have hw : ∀ j, wires d n j = P d ∨ wires d n j = Q d ∨
      wires d n j = side₀ d ∨ wires d n j = side₁ d := by
    simp only [wires,Fin.forall_fin_add,Fin.append_left,Fin.append_right]
    refine ⟨⟨fun _ => .inl trivial,fun _ => .inr (.inl trivial)⟩,?_⟩
    intro j
    fin_cases j
    · exact .inr (.inr (.inl rfl))
    exact .inr (.inr (.inr rfl))
  obtain ⟨T,ht,price⟩ := realize_family K (by omega : 0 < d) hw
  exact ⟨T,ht,((reversal d n hn).2.trans_eq price.symm)⟩

end Proof
