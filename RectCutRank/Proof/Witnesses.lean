import RectCutRank.Proof.Balance

namespace Proof.Square

open Spec Real

variable {m d : ℕ}

private theorem build (K : Type) [Field K] (hd : 0 < d) (hm : 0 < m)
    (k : Fin m → Fin 6) (u : Fin m → ℝ) (hu : ∀ j, 0 < u j)
    (bal : Balanced (log d) (fun i => ∑ j, u j * pattern d (k j) i)) :
    ∃ T : Fin m → Array4 K, (∀ j, ValidArray d (T j)) ∧ E_weighted T u = squareSupremum d := by
  choose T ht r using fun j => realize K hd (k j)
  refine ⟨T,ht,attain hd hm ht hu (fun j => ⟨_,r j⟩) ?_⟩
  unfold totals
  simp_rw [r]
  exact bal

theorem six (K : Type) [Field K] (hd : 6 ≤ d) :
    ∃ (T : Fin 6 → Array4 K) (u : Fin 6 → ℝ),
      (∀ j, ValidArray d (T j)) ∧ AtMostTwoPosWeights u ∧ E_weighted T u = squareSupremum d := by
  have hd' : 6 ≤ (d:ℝ) := by exact_mod_cast hd
  obtain ⟨_,p,q⟩ := margins hd'
  let R := matching d
  let u : Fin 6 → ℝ := ![R,R,1,1,1,1]
  have rp : 0 < R := p.trans q
  have hu (j) : 0 < u j := by fin_cases j <;> simp [u,rp]
  have bal : Balanced (log d) (mix d u) := by
    rw [balance_iff hd']
    simp [u,R]
    ring
  obtain ⟨T,ht,e⟩ := build K (d := d) (by omega) (by decide) id u hu bal
  refine ⟨T,u,ht,⟨R,1,rp,zero_lt_one,?_⟩,e⟩
  intro j
  fin_cases j <;> simp [u]

theorem four (K : Type) [Field K] (hd : 6 ≤ d) :
    ∃ (T : Fin 4 → Array4 K) (u : Fin 4 → ℝ),
      (∀ j, ValidArray d (T j)) ∧ (∀ j, 0 < u j) ∧ E_weighted T u = squareSupremum d := by
  have hd' : 6 ≤ (d:ℝ) := by exact_mod_cast hd
  obtain ⟨_,p,q⟩ := margins hd'
  let R := matching d
  let t := adjustment d
  let u : Fin 4 → ℝ := ![R-t,R+t,2,2]
  let w : Fin 6 → ℝ := ![R-t,R+t,2,2,0,0]
  let k : Fin 4 → Fin 6 := ![0,1,2,3]
  have hu (j) : 0 < u j := by
    fin_cases j <;> simp [u,R,t] <;> linarith only [p,q]
  have bal : Balanced (log d) (mix d w) := by
    rw [balance_iff hd']
    have h : ((d:ℝ)+1)*t = 2 := mul_div_cancel₀ _ (by positivity)
    simp [w,R]
    constructor <;> linarith only [h]
  have e : (fun i => ∑ j, u j * pattern d (k j) i) = mix d w := by
    funext i
    simp [mix,u,k,w,Fin.sum_univ_succ]
  obtain ⟨T,ht,v⟩ := build K (d := d) (by omega) (by decide) k u hu (by rw [e]; exact bal)
  exact ⟨T,u,ht,hu,v⟩

end Proof.Square
