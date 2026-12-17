import RectCutRank.Proof.Contacts

namespace Proof.Square

open Spec Real Ranks

def Balanced (L : ℝ) (R : CutProfile) : Prop :=
  R 0 = R 1 ∧ R 0 = R 2 ∧ R 0 = R 3 ∧ R 4 = R 5 ∧ squareEta L * R 0 = √2 * R 4

noncomputable def score (R : CutProfile) (H : ℝ) :=
  squarePrice (fun i => log (R i)) - 2 * log H

theorem law : 2*squareSiteWeight + squareBandWeight = 1 := by unfold squareSiteWeight; ring

theorem etaPos (L : ℝ) : 0 < squareEta L := by unfold squareEta squareZ; positivity

theorem dPos (L : ℝ) : 0 < squareD L := add_pos (etaPos L) (by unfold squareM; positivity)

theorem xMul (L : ℝ) : squareEta L * squareX L = 2*squareSiteWeight*squareD L :=
  mul_div_cancel₀ _ (etaPos L).ne'

theorem ratio (L : ℝ) : squareEta L * squareX L = √2 * squareY L := by
  have eq : 2*squareSiteWeight = √2*squareBandWeight := by
    unfold squareSiteWeight squareBandWeight
    linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [xMul,eq,squareY,mul_assoc]

theorem xyPos (L : ℝ) : 0 < squareX L ∧ 0 < squareY L := by
  have t : 0 < squareBandWeight := sub_pos.mpr
    ((Real.lt_sqrt zero_le_one).mpr (by norm_num))
  have y := mul_pos t (dPos L)
  exact ⟨pos_of_mul_pos_right ((ratio L).symm ▸ mul_pos (by positivity : (0:ℝ) < √2) y)
    (etaPos L).le,y⟩

private theorem tangent (a u : ℝ) (ha : 0 < a) (hu : 0 < u) :
    Sharp (a = u) (u*(log a - log u + 1)) a := by
  have hp := div_pos ha hu
  have e : u*(a/u) = a := mul_div_cancel₀ _ hu.ne'
  rw [← Real.log_div ha.ne' hu.ne']
  constructor
  · exact (mul_le_mul_of_nonneg_left
      (by linarith only [Real.log_le_sub_one_of_pos hp] : log (a/u)+1 ≤ a/u) hu.le).trans_eq e
  intro rev
  by_contra neq
  apply rev.not_gt
  exact (mul_lt_mul_of_pos_left (by
    linarith only [Real.log_lt_sub_one_of_pos hp (show a/u ≠ 1 by
      rw [ne_eq,div_eq_iff hu.ne',one_mul]; exact neq)] : log (a/u)+1 < a/u) hu).trans_eq e

/-- Every positive coordinate contributes a strict log tangent unless it is at its target. -/
theorem tangent_bound (L H : ℝ) (R : CutProfile) (h : 0 < H) (rp : ∀ i, 0 < R i)
    {P : Prop} (plane : Sharp P (functional L R) (4*squareD L*H)) :
    Sharp (P ∧ Balanced L R) (score R H) (squareBound L) := by
  obtain ⟨xp,yp⟩ := xyPos L
  let u := squareX L*H
  let v := squareY L*H
  have left (i) := tangent (R i) u (rp i) (mul_pos xp h)
  have right (i) := tangent (R i) v (rp i) (mul_pos yp h)
  have sites := ((((left 0).add (left 1)).add (left 2)).add (left 3)).mul (etaPos L)
  have bands := ((right 4).add (right 5)).mul (by norm_num : (0:ℝ) < 2)
  have tot := sites.add bands
  have eq :
      squareEta L * (u*(log (R 0)-log u+1)+u*(log (R 1)-log u+1)+
        u*(log (R 2)-log u+1)+u*(log (R 3)-log u+1)) +
        2*(v*(log (R 4)-log v+1)+v*(log (R 5)-log v+1)) =
      4*squareD L*H + 2*squareD L*H*(score R H-squareBound L) := by
    unfold u v score squarePrice squareBound
    rw [Real.log_mul xp.ne' h.ne',Real.log_mul yp.ne' h.ne']
    simp only [mul_add, ← mul_assoc, xMul, squareY]
    linarith only [congrArg (· * (squareD L*H)) law,congrArg (· * (squareD L*H*log H)) law]
  rw [eq] at tot
  have scale : 0 < 2*squareD L*H := mul_pos (mul_pos (by norm_num) (dPos L)) h
  unfold functional at plane
  constructor
  · apply sub_nonpos.mp
    apply nonpos_of_mul_nonpos_right _ scale
    linarith only [tot.1,plane.1]
  intro rev
  have nonneg := mul_nonneg scale.le (sub_nonneg.mpr rev)
  obtain ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e,f⟩ := tot.2 (by linarith only [plane.1,nonneg])
  refine ⟨plane.2 (by linarith only [tot.1,nonneg]), a.trans b.symm, a.trans c.symm,
    a.trans d.symm, e.trans f.symm, ?_⟩
  rw [a,e]
  unfold u v
  rw [← mul_assoc,ratio,mul_assoc]

theorem balanced_eq (L H : ℝ) (R : CutProfile) (h : 0 < H)
    (plane : functional L R = 4*squareD L*H) (bal : Balanced L R) :
    score R H = squareBound L := by
  obtain ⟨a,b,c,e,f⟩ := bal
  obtain ⟨xp,yp⟩ := xyPos L
  unfold functional at plane
  have xy : squareEta L*squareX L + squareY L = squareD L := by
    rw [xMul,squareY,← add_mul,law,one_mul]
  have y : R 4 = squareY L*H := by
    apply mul_left_cancel₀ (by positivity : √(2:ℝ)+1 ≠ 0)
    rw [← a,← b,← c,← e] at plane
    linarith only [plane,f,congrArg (· * H) xy,congrArg (· * H) (ratio L)]
  have x : R 0 = squareX L*H := by
    apply mul_left_cancel₀ (etaPos L).ne'
    rw [f,y,← mul_assoc,← ratio,mul_assoc]
  dsimp only [score,squarePrice,squareBound]
  rw [← a,← b,← c,← e,x,y,Real.log_mul xp.ne' h.ne',Real.log_mul yp.ne' h.ne']
  linarith only [congrArg (· * log H) law]

variable {K : Type} [Field K] {d m : ℕ}

noncomputable def totals (T : Fin m → Array4 K) (u : Fin m → ℝ) : CutProfile :=
  fun i => ∑ j, u j * realRanks (T j) i

noncomputable def mass (T : Fin m → Array4 K) (u : Fin m → ℝ) :=
  ∑ j, u j * squareRate (logProfile (T j))

theorem mass_pos (hm : 0 < m) (T : Fin m → Array4 K) {u : Fin m → ℝ} (hu : ∀ j, 0 < u j) :
    0 < mass T u := by
  let _ : NeZero m := ⟨hm.ne'⟩
  exact Finset.sum_pos (fun j _ => mul_pos (hu j) (Real.exp_pos _)) Finset.univ_nonempty

theorem total_pos (hm : 0 < m) {T : Fin m → Array4 K} {u : Fin m → ℝ}
    (ht : ∀ j, ValidArray d (T j)) (hu : ∀ j, 0 < u j) (i : Fin 6) :
    0 < totals T u i := by
  let _ : NeZero m := ⟨hm.ne'⟩
  exact Finset.sum_pos (fun j _ => mul_pos (hu j)
    (Nat.cast_pos.mpr (rankPos (ht j) i))) Finset.univ_nonempty

theorem distribute (L : ℝ) (T : Fin m → Array4 K) (u : Fin m → ℝ) :
    functional L (totals T u) = ∑ j, u j * functional L (realRanks (T j)) := by
  simp only [functional,totals,← Finset.sum_add_distrib,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem weighted (hd : 6 ≤ d) (hm : 0 < m) {T : Fin m → Array4 K} {u : Fin m → ℝ}
    (ht : ∀ j, ValidArray d (T j)) (hu : ∀ j, 0 < u j) :
    Sharp ((∀ j, ∃ k, realRanks (T j) = pattern d k) ∧ Balanced (log d) (totals T u))
      (E_weighted T u) (squareSupremum d) := by
  apply tangent_bound _ _ _ (mass_pos hm T hu) (total_pos hm ht hu)
  have point (j) := (block_bound hd (ht j)).mul (hu j)
  have each := fun j (_ : j ∈ Finset.univ) => (point j).1
  have le := Finset.sum_le_sum each
  rw [distribute,mass,Finset.mul_sum]
  simp_rw [mul_left_comm (4*squareD _) (u _)]
  exact ⟨le, fun rev j => (point j).2
    (((Finset.sum_eq_sum_iff_of_le each).mp (le.antisymm rev)) j (Finset.mem_univ _)).ge⟩

theorem attain (hd : 0 < d) (hm : 0 < m) {T : Fin m → Array4 K} {u : Fin m → ℝ}
    (ht : ∀ j, ValidArray d (T j)) (hu : ∀ j, 0 < u j)
    (hk : ∀ j, ∃ k, realRanks (T j) = pattern d k)
    (bal : Balanced (log d) (totals T u)) : E_weighted T u = squareSupremum d := by
  refine balanced_eq (log d) (mass T u) (totals T u) (mass_pos hm T hu) ?_ bal
  rw [distribute,mass,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨k,r⟩ := hk j
  have e := contact_eq (log d) k
  rw [Real.exp_log (Nat.cast_pos.mpr hd)] at e
  rw [r,e,(ranked hd (ht j)).mpr r,mul_left_comm]

end Proof.Square
