import RectCutRank.Proof.Tangent

namespace Proof.Square

open Spec Real

/-- The prescribed site-to-band ratio cannot be a ratio of positive integers. -/
theorem irrational (d : ℕ) (hd : 0 < d) (a b : ℕ) (ha : 0 < (a : ℝ)) (hb : 0 < (b : ℝ)) :
    squareEta (log d)*a ≠ √(2:ℝ)*b := by
  let L := log (d:ℝ)
  have integer : exp L = d := Real.exp_log (Nat.cast_pos.mpr hd)
  have zp : 0 < squareZ L := Real.exp_pos _
  have zp2 : squareZ L^2 = exp L := by
    rw [squareZ,pow_two,← Real.exp_add,add_halves]
  change squareEta L*a ≠ √(2:ℝ)*b
  intro e
  have dz : squareZ L^2 = (d:ℝ) := zp2.trans integer
  have pos : 0 < (d:ℝ) := integer ▸ Real.exp_pos L
  have mul : (√(2:ℝ)*b-a)*squareZ L = (d+1:ℝ)*a := by
    rw [← e,squareEta,← dz]
    field_simp
    ring
  have sq := congrArg (· ^ 2) mul
  rw [mul_pow,mul_pow,dz,sub_sq,mul_pow,Real.sq_sqrt (by norm_num)] at sq
  have no (p q : ℕ) (hq : 0 < q) : p^2 ≠ 2*q^2 := by
    induction q using Nat.strongRecOn generalizing p with
    | ind q ih =>
      intro e
      obtain ⟨r,rfl⟩ := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ p^2 from ⟨q^2,e⟩)
      have r2 : q^2 = 2*r^2 := by linarith only [e]
      have rp : 0 < r := by
        by_contra! h
        have := Nat.eq_zero_of_le_zero h
        simp [this] at r2
        omega
      have lt : r < q := by
        by_contra! h
        linarith only [Nat.pow_le_pow_left h 2,r2,show 0 < r^2 by positivity]
      exact ih r lt q rp r2
  let u : ℕ := 2*d*b^2+d*a^2
  let v : ℕ := (d+1)^2*a^2
  let q : ℕ := 2*d*a*b
  have e : (u:ℝ) = (v:ℝ) + √(2:ℝ)*q := by
    unfold u v q
    push_cast
    linarith only [sq]
  have le : v ≤ u := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [e]
    exact le_add_of_nonneg_right (by positivity)
  apply no (u-v) q (Nat.cast_pos.mp (show 0 < (q:ℝ) by unfold q; push_cast; positivity))
  have key : ((u-v:ℕ):ℝ)^2 = 2*(q:ℝ)^2 := by
    rw [Nat.cast_sub le,e,add_sub_cancel_left,mul_pow,Real.sq_sqrt (by norm_num)]
  exact_mod_cast key

/-- Equality of sums in the two weights determines each multiplicity. -/
def Independent (x y : ℝ) :=
  ∀ a b c e : ℕ, a*x+b*y = c*x+e*y → a=c ∧ b=e

private theorem independent_of_not_ratio {x y : ℝ} (xp : 0 < x) (yp : 0 < y)
    (irr : ∀ p q : ℕ, 0 < p → 0 < q → (p:ℝ)*x ≠ (q:ℝ)*y) : Independent x y := by
  have le (a b c e : ℕ) (h : (a:ℝ)*x+b*y = c*x+e*y) : a ≤ c := by
    by_contra! gt
    have g : b < e := by
      by_contra! ge
      linarith only [h,mul_lt_mul_of_pos_right (Nat.cast_lt.mpr gt) xp,
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ge) yp.le]
    apply irr (a-c) (e-b) (by omega) (by omega)
    rw [Nat.cast_sub gt.le,Nat.cast_sub g.le]
    linarith only [h]
  intro a b c e h
  have eq := (le a b c e h).antisymm (le c e a b h.symm)
  subst c
  exact ⟨rfl,Nat.cast_injective (R := ℝ) (mul_right_cancel₀ yp.ne' (add_left_cancel h))⟩

variable {m : ℕ} {x y : ℝ} {u : Fin m → ℝ}

theorem split_sum (hu : ∀ j, u j = x ∨ u j = y) (f : Fin m → ℕ) :
    ∃ a b : ℕ, (∑ j, u j * f j) = (a:ℝ)*x+b*y := by
  classical
  refine ⟨∑ j, if u j = x then f j else 0, ∑ j, if u j = x then 0 else f j, ?_⟩
  rw [Nat.cast_sum,Nat.cast_sum,Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : u j = x
  · simp [h,mul_comm]
  rw [ite_eq_right h,ite_eq_right h,(hu j).resolve_left h,Nat.cast_zero,zero_mul,zero_add,mul_comm]

theorem independence {K : Type} [Field K] {T : Fin m → Array4 K} {d : ℕ}
    (hd : 0 < d) (hm : 0 < m) (ht : ∀ j, ValidArray d (T j)) (xp : 0 < x) (yp : 0 < y)
    (hu : ∀ j, u j = x ∨ u j = y) (bal : Balanced (log d) (totals T u)) : Independent x y := by
  have pos (j) : 0 < u j := (hu j).elim (fun h => h.symm ▸ xp) (fun h => h.symm ▸ yp)
  apply independent_of_not_ratio xp yp
  intro p q hp hq eq
  have scaled (i) : ∃ n : ℕ, 0 < (n:ℝ) ∧ totals T u i*p = n*y := by
    obtain ⟨a,b,h⟩ := split_sum hu (fun j => flatteningRanks (T j) i)
    change totals T u i = _ at h
    have e : totals T u i*p = ((a*q+b*p:ℕ):ℝ)*y := by
      rw [h]
      push_cast
      linarith only [congrArg (· * (a:ℝ)) eq]
    exact ⟨_,pos_of_mul_pos_left (e ▸ mul_pos (total_pos hm ht pos i) (Nat.cast_pos.mpr hp)) yp.le,e⟩
  obtain ⟨a,pa,ha⟩ := scaled 0
  obtain ⟨b,pb,hb⟩ := scaled 4
  apply irrational d hd a b pa pb
  apply mul_right_cancel₀ yp.ne'
  rw [mul_assoc, ← ha, ← mul_assoc, bal.2.2.2.2, mul_assoc, hb, mul_assoc]

end Proof.Square
