import RectCutRank.Proof.Uniform.Support

namespace Proof.Uniform

open Real Set
open Proof.Aspect (Shape Fits Bounds)

theorem small_optimum (d : ℕ) (small : 2 ≤ d) (large : d ≤ 5) (m : ℕ) [NeZero m] :
    (∀ X : Fin m → Shape, (∀ i, Fits d (X i)) →
      excess X ≤ spectral X ∧ spectral X ≤ cap d ∧
      (spectral X = cap d ↔ Balanced d X) ∧ (excess X = cap d ↔ Balanced d X)) ∧
    ((∃ X : Fin m → Shape, (∀ i, Fits d (X i)) ∧ spectral X = cap d) ↔ 2 ∣ m) := by
  have dp : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  have mp : 0 < radius d := by unfold radius; positivity
  have tl : 41/99 ≤ t := by
    unfold t
    linarith only [(Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 140/99)).mpr (by norm_num : (140/99:ℝ)^2 < 2)]
  have tu : t ≤ 29/70 := by
    unfold t
    linarith only [(Real.sqrt_lt (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (0:ℝ) ≤ 99/70)).mpr
      (by norm_num)]
  have law : 2*s+t = 1 := by unfold s; ring
  have sp : 0 < s := by linarith only [tu,law]
  have tp : 0 < t := by linarith only [tl]
  obtain ⟨full,strict⟩ := support d small large
  have cm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have pos (X : Fin m → Shape) : 0 < total X :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have compare (X : Fin m → Shape) : excess X ≤ spectral X := by
    let M := Finset.univ.sup' Finset.univ_nonempty (fun j => price (X j))
    have u : total X ≤ ∑ _ : Fin m, exp (M/2) :=
      Finset.sum_le_sum fun j _ => Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_right (Finset.le_sup' (fun j => price (X j)) (Finset.mem_univ j)) (by norm_num))
    have h := Real.log_le_log (pos X) u
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      Real.log_mul cm.ne' (Real.exp_pos _).ne',Real.log_exp] at h
    change price (pack X)-M-2*log m ≤ _
    unfold spectral
    linarith only [h]
  have tangent (X : Fin m → Shape) (hx : ∀ j, Fits d (X j)) :
      total X * (spectral X-cap d+2) ≤ ∑ j, bill d (X j) := by
    let z := pack X
    let H := total X
    let M := radius d
    have hp : 0 < H := pos X
    have r : 0 < M := mp
    have px (i : Fin m) : 0 < (X i).1 ∧ 0 < (X i).2.1 ∧
        0 < (X i).2.2.1 ∧ 0 < (X i).2.2.2.1 ∧ 0 < (X i).2.2.2.2.1 ∧
        0 < (X i).2.2.2.2.2 := by
      specialize hx i
      generalize X i = x at hx ⊢
      rcases x with ⟨a,b,c,e,u,v⟩
      obtain ⟨pa,pb,pc,pe,_,_,_,_,h,_,j,_⟩ := hx
      have pu : 0 < u := Nat.pos_of_ne_zero fun z => by
        have w := h.1
        rw [z,mul_zero] at w
        exact pa.not_ge w
      have pv : 0 < v := Nat.pos_of_ne_zero fun z => by
        have w := j.1
        rw [z,mul_zero] at w
        exact pb.not_ge w
      exact ⟨pa,pb,pc,pe,pu,pv⟩
    have ok : 0 < z.1 ∧ 0 < z.2.1 ∧ 0 < z.2.2.1 ∧ 0 < z.2.2.2.1 ∧
        0 < z.2.2.2.2.1 ∧ 0 < z.2.2.2.2.2 :=
      ⟨Finset.sum_pos (fun i _ => (px i).1) Finset.univ_nonempty,
       Finset.sum_pos (fun i _ => (px i).2.1) Finset.univ_nonempty,
       Finset.sum_pos (fun i _ => (px i).2.2.1) Finset.univ_nonempty,
       Finset.sum_pos (fun i _ => (px i).2.2.2.1) Finset.univ_nonempty,
       Finset.sum_pos (fun i _ => (px i).2.2.2.2.1) Finset.univ_nonempty,
       Finset.sum_pos (fun i _ => (px i).2.2.2.2.2) Finset.univ_nonempty⟩
    have sum : bill d z = ∑ j, bill d (X j) := by
      simp only [z,pack,bill,S,U,Nat.cast_add,Nat.cast_sum,Finset.sum_add_distrib,div_eq_mul_inv,
        ← Finset.mul_sum,← Finset.sum_mul]
    rw [← sum]
    change H*(price z-2*log H-2*t*log M+2) ≤ s*S z + t*U z/M
    have single (x : ℕ) (h : 0 < x) : H*(log x-log H+1) ≤ x := by
      have p : 0 < (x:ℝ) := Nat.cast_pos.mpr h
      have e := Real.log_le_sub_one_of_pos (div_pos p hp)
      rw [Real.log_div p.ne' hp.ne'] at e
      rw [mul_comm]
      exact (le_div_iff₀ hp).mp (by linarith only [e])
    have pair (x : ℕ) (h : 0 < x) : H*(log x-log H-log M+1) ≤ x/M := by
      have p : 0 < (x:ℝ) := Nat.cast_pos.mpr h
      have e := Real.log_le_sub_one_of_pos (div_pos (div_pos p r) hp)
      rw [Real.log_div (div_pos p r).ne' hp.ne',Real.log_div p.ne' r.ne'] at e
      rw [mul_comm]
      exact (le_div_iff₀ hp).mp (by linarith only [e])
    rcases z with ⟨a,b,c,e,u,v⟩
    obtain ⟨pa,pb,pc,pe,pu,pv⟩ := ok
    simp only [price,A,B,S,U,Nat.cast_mul,Nat.cast_add]
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      mul_div_assoc,add_div]
    linarith only [mul_le_mul_of_nonneg_left (single _ pa) sp.le,
      mul_le_mul_of_nonneg_left (single _ pb) sp.le,mul_le_mul_of_nonneg_left (single _ pc) sp.le,
      mul_le_mul_of_nonneg_left (single _ pe) sp.le,mul_le_mul_of_nonneg_left (pair _ pu) tp.le,
      mul_le_mul_of_nonneg_left (pair _ pv) tp.le,
      congrArg (· * H) law,congrArg (· * (H*log H)) law]
  have distinct : Q d ≠ P d := by
    have b : 1 < d*d := (show 1 < 2*2 by decide).trans_le (Nat.mul_le_mul small small)
    intro eq
    exact b.ne' (congrArg (fun x : Shape => x.2.2.2.2.1) eq)
  have pureBounds (X : Fin m → Shape) (pure : ∀ j, X j = P d ∨ X j = Q d) :
      excess X = spectral X ∧ spectral X ≤ cap d ∧ (spectral X = cap d ↔ 2*copies d X=m) := by
    let k := copies d X
    let M := radius d
    let H := (m:ℝ)*d
    have hp : 0 < H := by unfold H; positivity
    have hm : 0 < M := mp
    have unit (i : Fin m) := full (X i) (pure i)
    have mass : total X = H := by
      simp only [total,(unit _).2.1,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,H]
    have cost : Finset.univ.sup' Finset.univ_nonempty (fun j => price (X j)) = 2*log d := by
      refine le_antisymm (Finset.sup'_le _ _ fun i _ => (unit i).1.le) ?_
      exact (unit 0).1.ge.trans (Finset.le_sup' (fun i => price (X i)) (Finset.mem_univ 0))
    constructor
    · rw [excess,spectral,mass,cost,show log H = log m + log d from Real.log_mul cm.ne' dp.ne']
      ring
    let z := pack X
    have sites (i : Fin m) : (X i).1=d ∧ (X i).2.1=d ∧ (X i).2.2.1=d ∧ (X i).2.2.2.1=d := by
      rcases pure i with h|h <;> simp [h,P,Q]
    have sa : (A z:ℝ) = H^4 := by
      simp only [A,z,pack,(sites _).1,(sites _).2.1,(sites _).2.2.1,(sites _).2.2.2,
        Finset.sum_const, Finset.card_univ,Fintype.card_fin,smul_eq_mul,H]
      push_cast
      ring
    let mark := fun i : Fin m => if X i = P d then (1:ℝ) else 0
    have count : ∑ i, mark i = (k:ℝ) := Finset.sum_boole _ _
    have h1 (i : Fin m) :
        ((X i).2.2.2.2.1:ℝ) = (d:ℝ)^2 - mark i*(d^2-1) := by
      rcases pure i with h|h
      · rw [show mark i = 1 by simp [mark,h],h]
        change ((1:ℕ):ℝ) = _
        push_cast; ring
      rw [show mark i = 0 by simp [mark,h,distinct],h]
      change ((d*d:ℕ):ℝ) = _
      push_cast; ring
    have h2 (i : Fin m) :
        ((X i).2.2.2.2.2:ℝ) = 1 + mark i*(d^2-1) := by
      rcases pure i with h|h
      · rw [show mark i = 1 by simp [mark,h],h]
        change ((d*d:ℕ):ℝ) = _
        push_cast; ring
      rw [show mark i = 0 by simp [mark,h,distinct],h]
      change ((1:ℕ):ℝ) = _
      push_cast; ring
    let error := ((k:ℝ) - (m:ℝ)/2)*(d^2-1)
    have sb : (B z:ℝ) = (M*H)^2-error^2 := by
      simp only [B,z,pack,Nat.cast_mul,Nat.cast_sum,h1,h2,Finset.sum_sub_distrib,
        Finset.sum_add_distrib,← Finset.sum_mul,count,Finset.sum_const,
        Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      unfold error M H radius
      field_simp
      ring
    have bp : 0 < (B z:ℝ) := by
      have up (i : Fin m) : 0 < (X i).2.2.2.2.1 ∧ 0 < (X i).2.2.2.2.2 := by
        have dn : 0 < d := by omega
        rcases pure i with h|h <;> simp [h,P,Q,mul_pos dn dn]
      exact Nat.cast_pos.mpr (mul_pos (Finset.sum_pos (fun i _ => (up i).1) Finset.univ_nonempty)
        (Finset.sum_pos (fun i _ => (up i).2) Finset.univ_nonempty))
    have le : (B z:ℝ) ≤ (M*H)^2 := sb.le.trans (sub_le_self _ (sq_nonneg _))
    have transfer : spectral X = cap d + t*(log (B z) - log ((M*H)^2)) := by
      rw [spectral,mass,price]
      change s*log (A z) + t*log (B z)-2*log H =
        2*t*log M + t*(log (B z)-log ((M*H)^2))
      rw [sa,Real.log_pow,Real.log_pow,Real.log_mul hm.ne' hp.ne']
      push_cast
      linarith only [congrArg (· * log H) law]
    rw [transfer]
    refine ⟨add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos tp.le
      (sub_nonpos.mpr (Real.log_le_log bp le))),?_⟩
    constructor
    · intro h
      have e : error = 0 := by
        by_contra n
        have v := Real.log_lt_log bp (sb.trans_lt (sub_lt_self _ (sq_pos_of_ne_zero n)))
        linarith only [h,mul_neg_of_pos_of_neg tp (sub_neg.mpr v)]
      have dif : 0 < (d:ℝ)^2-1 := by
        have r : 2 ≤ (d:ℝ) := by exact_mod_cast small
        nlinarith only [r]
      have e1 : (k:ℝ)-(m:ℝ)/2 = 0 := (mul_eq_zero.mp e).resolve_right dif.ne'
      exact_mod_cast (show 2*(k:ℝ) = m by linarith only [e1])
    · intro cnt
      have e : 2*(k:ℝ) = m := by exact_mod_cast cnt
      have z0 : error = 0 := by unfold error; rw [show (k:ℝ)-(m:ℝ)/2=0 by linarith only [e],zero_mul]
      rw [sb,z0]
      ring_nf
  have attain : (∃ X : Fin m → Shape, (∀ j, Fits d (X j)) ∧ Balanced d X) ↔ 2 ∣ m := by
    constructor
    · rintro ⟨X,_,_,e⟩
      exact ⟨copies d X,e.symm⟩
    rintro ⟨n,h⟩
    rw [two_mul] at h
    have make : ∃ X : Fin (n+n) → Shape, (∀ j, Fits d (X j)) ∧ Balanced d X := by
      let X := Fin.append (fun _ : Fin n => P d) (fun _ : Fin n => Q d)
      have hw : ∀ i, X i=P d ∨ X i=Q d := by
        simp only [X,Fin.forall_fin_add,Fin.append_left,Fin.append_right]
        simp
      have localFit (x : Shape) (p : x=P d ∨ x=Q d) : Fits d x := by
        have dp : 0 < d := by omega
        have ge : 1 < d*d := (show 1 < 2*2 by decide).trans_le (Nat.mul_le_mul small small)
        have le : d ≤ d*(d*d) := Nat.le_mul_of_pos_right _ (by omega)
        rcases p with rfl|rfl <;> simp [Fits,Bounds,P,Q,dp,ge.ne',ge.le,le]
      refine ⟨X,fun i => localFit _ (hw i),hw,?_⟩
      have c : copies d X = n := by
        change (Finset.univ.filter fun i => X i=P d).card = n
        have k := Finset.sum_boole (R := ℕ) (fun i => X i=P d) Finset.univ
        simp only [X,Fin.sum_univ_add,Fin.append_left,Fin.append_right] at k
        simpa [X,distinct] using k.symm
      rw [c,two_mul]
    revert make
    rw [h]
    exact id
  have resolve (X : Fin m → Shape) (hx : ∀ i, Fits d (X i)) :
      excess X ≤ spectral X ∧ spectral X ≤ cap d ∧
      (spectral X = cap d ↔ Balanced d X) ∧ (excess X = cap d ↔ Balanced d X) := by
    refine ⟨compare X,?_⟩
    by_cases matchesAll : ∀ i, X i=P d ∨ X i=Q d
    · obtain ⟨eq,hi,iff⟩ := pureBounds X matchesAll
      have yes : spectral X = cap d ↔ Balanced d X :=
        iff.trans ⟨fun h => ⟨matchesAll,h⟩,And.right⟩
      exact ⟨hi,yes,by rw [eq]; exact yes⟩
    obtain ⟨i,no⟩ := not_forall.mp matchesAll
    have lower : (∑ j, bill d (X j)) < ∑ j, 2*rate (X j) := by
      apply Finset.sum_lt_sum
      · intro j _
        by_cases h : X j=P d ∨ X j=Q d
        · obtain ⟨_,a,b⟩ := full _ h
          rw [a,b]
        exact (strict _ (hx j) h).le
      exact ⟨i,Finset.mem_univ i,strict _ (hx i) no⟩
    rw [← Finset.mul_sum] at lower
    have h : spectral X < cap d := by
      apply lt_of_mul_lt_mul_left _ (pos X).le
      have u := (tangent X hx).trans_lt lower
      change total X*(spectral X-cap d+2) < 2*total X at u
      linarith only [u]
    have impossible : ¬ Balanced d X := fun k => no (k.1 i)
    exact ⟨h.le,iff_of_false h.ne impossible,iff_of_false ((compare X).trans_lt h).ne impossible⟩
  refine ⟨resolve,?_⟩
  rw [← attain]
  exact exists_congr fun X => and_congr_right fun hx => (resolve X hx).2.2.1

end Proof.Uniform
