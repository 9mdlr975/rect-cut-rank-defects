import RectCutRank.Proof.Balance
import RectCutRank.Proof.Independence

namespace Proof.Square

open Spec Real Finset

variable {m d : ℕ} {u : Fin m → ℝ}

def fiber (k : Fin m → Fin 6) (i : Fin 6) := univ.filter (fun j => k j = i)

noncomputable def weights (k : Fin m → Fin 6) (u : Fin m → ℝ) (i : Fin 6) :=
  ∑ j ∈ fiber k i, u j

theorem group {K : Type} [Field K] {T : Fin m → Array4 K}
    {k : Fin m → Fin 6} (r : ∀ j, realRanks (T j) = pattern d (k j)) :
    totals T u = mix d (weights k u) := by
  funext i
  unfold totals mix weights fiber
  rw [← sum_fiberwise univ k (fun j => u j * realRanks (T j) i)]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun j hj => ?_
  rw [r j,(mem_filter.mp hj).2]

private theorem counts (k : Fin m → Fin 6) :
    (fiber k 0).card + ((fiber k 1).card + ((fiber k 2).card + ((fiber k 3).card +
    ((fiber k 4).card + (fiber k 5).card)))) = m := by
  simpa [fiber,Fin.sum_univ_succ] using sum_fiberwise univ k (fun _ => (1:ℕ))

private theorem splitWeights {x y : ℝ} (hu : ∀ j, u j = x ∨ u j = y)
    (k : Fin m → Fin 6) (i : Fin 6) :
    ∃ a b : ℕ, a+b = (fiber k i).card ∧ weights k u i = (a:ℝ)*x+b*y := by
  classical
  let s := fiber k i
  let p := fun j => u j = x
  refine ⟨_,_,card_filter_add_card_filter_not (s := s) p,?_⟩
  have a : ∑ j ∈ s.filter p, u j = (s.filter p).card • x :=
    sum_eq_card_nsmul fun j h => (mem_filter.mp h).2
  have b : ∑ j ∈ s.filter (fun j => ¬p j), u j = (s.filter (fun j => ¬p j)).card • y :=
    sum_eq_card_nsmul fun j h => (hu j).resolve_left (mem_filter.mp h).2
  change ∑ j ∈ s, u j = _
  rw [← sum_filter_add_sum_filter_not s p u,a,b,nsmul_eq_mul,nsmul_eq_mul]

/-- If just one pair of sides occurs, each weight's side count is divisible
    by d+1. Fewer than d+1 inputs cannot supply even one such side. -/
private theorem noPair {x y : ℝ} (hu : ∀ j, u j = x ∨ u j = y) (ind : Independent x y)
    (k : Fin m → Fin 6) (i j s t : Fin 6)
    (few : (fiber k s).card + (fiber k t).card < d+1)
    (bal : ((d:ℝ)+1)*(weights k u i - weights k u j) = weights k u s + weights k u t) :
    (fiber k s).card + (fiber k t).card = 0 := by
  obtain ⟨a,b,_,ei⟩ := splitWeights hu k i
  obtain ⟨c,e,_,ej⟩ := splitWeights hu k j
  obtain ⟨f,g,cs,es⟩ := splitWeights hu k s
  obtain ⟨h,l,ct,et⟩ := splitWeights hu k t
  rw [ei,ej,es,et] at bal
  have eq := ind ((d+1)*a) ((d+1)*b) ((d+1)*c+(f+h)) ((d+1)*e+(g+l))
    (by push_cast; linarith only [bal])
  have zero (a b c : ℕ) (lt : c < d+1) (h : (d+1)*a = (d+1)*b+c) : c = 0 := by
    apply Nat.eq_zero_of_dvd_of_lt _ lt
    apply (Nat.dvd_add_iff_right (dvd_mul_right (d+1) b)).mpr
    rw [← h]
    exact dvd_mul_right _ _
  have z1 := zero a c (f+h) (by omega) eq.1
  have z2 := zero b e (g+l) (by omega) eq.2
  omega

/-- The balancing adjustment is smaller than the mean matching weight.
    Both matchings are mandatory, along with one opposite pair of sides. -/
private theorem mandatory (hd : 6 ≤ d) (hm : 0 < m) (k : Fin m → Fin 6)
    (hu : ∀ j, 0 < u j) (bal : Balanced (log d) (mix d (weights k u))) :
    0 < weights k u 0 ∧ 0 < weights k u 1 ∧ (0 < weights k u 2 ∨ 0 < weights k u 4) := by
  have hd' : 6 ≤ (d:ℝ) := by exact_mod_cast hd
  let w := weights k u
  obtain ⟨c,e,diff,total⟩ := (balance_iff hd' w).mp bal
  have nn (i) : 0 ≤ w i := sum_nonneg fun j _ => (hu j).le
  have sites : 0 < w 2 + w 4 := by
    have all : 0 < ∑ i, w i := by
      let _ : NeZero m := ⟨hm.ne'⟩
      rw [show ∑ i, w i = ∑ j, u j from sum_fiberwise univ k u]
      exact sum_pos (fun j _ => hu j) univ_nonempty
    simp [Fin.sum_univ_succ] at all
    by_contra! nonpos
    have z : w 2 + w 4 = 0 := le_antisymm nonpos (add_nonneg (nn 2) (nn 4))
    rw [z,mul_zero] at total
    linarith only [c,e,z,total,all]
  have large := mul_lt_mul_of_pos_right (margins hd').2.2 sites
  rw [← total] at large
  have dp : 0 < (d:ℝ)+1 := by positivity
  have h := mul_lt_mul_of_pos_left large dp
  rw [← mul_assoc,show ((d:ℝ)+1)*adjustment d = 2 from mul_div_cancel₀ _ dp.ne'] at h
  refine ⟨?_,?_,?_⟩
  · apply pos_of_mul_pos_right _ dp.le
    linarith only [h,diff,nn 4]
  · apply pos_of_mul_pos_right _ dp.le
    linarith only [h,diff,nn 2]
  exact (lt_or_ge 0 (w 2)).imp_right fun he => by linarith only [he,sites]

theorem minimum (hd : 6 ≤ d) (hm : 0 < m) (k : Fin m → Fin 6) (hu : ∀ j, 0 < u j)
    (bal : Balanced (log d) (mix d (weights k u))) :
    4 ≤ m ∧ (∀ x y, (∀ j, u j = x ∨ u j = y) → Independent x y → 6 ≤ m) := by
  have hd' : 6 ≤ (d:ℝ) := by exact_mod_cast hd
  let w := weights k u
  have pos (i) (h : 0 < w i) : 0 < (fiber k i).card := by
    by_contra! le
    have eq := card_eq_zero.mp (Nat.eq_zero_of_le_zero le)
    simp [w,weights,eq] at h
  obtain ⟨a,b,sides⟩ := mandatory hd hm k hu bal
  obtain ⟨c,e,diff,_⟩ := (balance_iff hd' w).mp bal
  have sum := counts k
  have a0 := pos _ a
  have b0 := pos _ b
  have nn (i) : 0 ≤ w i := sum_nonneg fun j _ => (hu j).le
  have pair : (0 < (fiber k 2).card ∧ 0 < (fiber k 3).card) ∨
      (0 < (fiber k 4).card ∧ 0 < (fiber k 5).card) := by
    rcases sides with h|h
    · exact .inl ⟨pos _ h,pos _ (c ▸ h)⟩
    exact .inr ⟨pos _ h,pos _ (e ▸ h)⟩
  refine ⟨by omega,?_⟩
  intro x y two ind
  by_contra! small
  by_cases h : 0 < w 2 ∧ 0 < w 4
  · have s := pos 2 h.1
    have t := pos 3 (by rw [← c]; exact h.1)
    have r := pos 4 h.2
    have v := pos 5 (by rw [← e]; exact h.2)
    omega
  rcases not_and_or.mp h with z|z
  · have zero : w 2 = 0 := le_antisymm (le_of_not_gt z) (nn 2)
    have p := pos 4 (sides.resolve_left z)
    have impossible := noPair (d := d) two ind k 0 1 4 5 (by omega)
      (by change ((d:ℝ)+1)*(w 0-w 1) = w 4+w 5; linarith only [zero,diff,e])
    omega
  have zero : w 4 = 0 := le_antisymm (le_of_not_gt z) (nn 4)
  have p := pos 2 (sides.resolve_right z)
  have impossible := noPair (d := d) two ind k 1 0 2 3 (by omega)
    (by change ((d:ℝ)+1)*(w 1-w 0) = w 2+w 3; linarith only [zero,diff,c])
  omega

end Proof.Square
