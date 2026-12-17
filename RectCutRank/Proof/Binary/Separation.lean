import RectCutRank.Proof.Binary.Duel1
import RectCutRank.Proof.Binary.Duel2
import RectCutRank.Proof.Binary.Duel3
import RectCutRank.Proof.Binary.Duel4

namespace Proof.Binary.Duel

open Real
open Proof.Aspect (Shape)

theorem separation :
    (∀ x : Shape, 0 < volume x → score x = geometric x) ∧
    P ∈ catalogue ∧ Q ∈ catalogue ∧ Z ∈ catalogue ∧
    (∀ x ∈ catalogue, ∀ y ∈ catalogue,
      gap x y ≤ log 180/3 ∧ (gap x y = log 180/3 ↔ PairOf x y P Z) ∧
      (¬ PairOf x y P Z → gap x y ≤ log 162/3) ∧
      excess x y ≤ excess P Q ∧ (excess x y = excess P Q ↔ PairOf x y P Q) ∧
      (log (5/3)/3 < excess x y ↔ PairOf x y P Q)) := by
  have identify (x : Shape) (ok : 0 < volume x) : score x = geometric x := by
    rcases x with ⟨a,b,c,d,u,v⟩
    change 0 < a*b*c*d*u*v^2 at ok
    have pa : 0 < a := Nat.pos_of_ne_zero fun h => by simp [h] at ok
    have pb : 0 < b := Nat.pos_of_ne_zero fun h => by simp [h] at ok
    have pc : 0 < c := Nat.pos_of_ne_zero fun h => by simp [h] at ok
    have pd : 0 < d := Nat.pos_of_ne_zero fun h => by simp [h] at ok
    have pu : 0 < u := Nat.pos_of_ne_zero fun h => by simp [h] at ok
    have pv : 0 < v := Nat.pos_of_ne_zero fun h => by simp [h] at ok
    have e : √(1+(4/3:ℝ)^2) = 5/3 :=
      (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
    simp only [score,volume,geometric,e]
    push_cast
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,
      Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity)]
    push_cast
    ring
  have scanned : scan = true :=
    all_rows (fun x => catalogue.all fun y => audit x y) audit1 audit2 audit3 audit4
  have book (x y : Shape) (a : x ∈ catalogue) (b : y ∈ catalogue) :
      let n := volume (add x y)
      let m := max (volume x) (volume y)
      0 < n ∧
      ((PairOf x y P Z ∧ n = 180*m) ∨ (¬ PairOf x y P Z ∧ n ≤ 162*m)) ∧
      ((PairOf x y P Q ∧ 5*(tick x+tick y+2)^7 < 3*100^7*n) ∨
        (¬ PairOf x y P Q ∧ 3*100^7*n < 5*(tick x+tick y)^7)) := by
    have h : audit x y = true := List.all_eq_true.mp (List.all_eq_true.mp scanned x a) y b
    have yes (p q : Shape) : paired x y p q = true ↔ PairOf x y p q := by
      simp [paired,PairOf]
    have no (p q : Shape) : paired x y p q = false ↔ ¬PairOf x y p q := by
      rw [← yes,Bool.not_eq_true]
    simpa only [yes,no,audit,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
      decide_eq_true_eq,decide_eq_false_iff_not,and_assoc] using h
  have bounds : (catalogue.all fun x => decide (0 < volume x ∧
      (tick x)^7 ≤ 100^7 * volume x ∧ 100^7 * volume x < (tick x+1)^7)) = true := by decide +kernel
  have measured (x : Shape) (hx : x ∈ catalogue) :
      0 < (volume x : ℝ) ∧ (tick x:ℝ) ≤ 100*rate x ∧ 100*rate x < (tick x:ℝ)+1 := by
    obtain ⟨p,u,v⟩ : 0 < volume x ∧ (tick x)^7 ≤ 100^7*volume x ∧
        100^7*volume x < (tick x+1)^7 := of_decide_eq_true (List.all_eq_true.mp bounds x hx)
    have pos : 0 < (volume x : ℝ) := Nat.cast_pos.mpr p
    have pr : 0 < rate x := Real.exp_pos _
    have power : rate x ^ 7 = (volume x : ℝ) := by
      unfold rate score
      rw [← Real.exp_nat_mul, show (↑(7:ℕ):ℝ)*(log (volume x)/3/(7/3)) = log (volume x) by
        push_cast; ring,Real.exp_log pos]
    refine ⟨pos,?_,?_⟩
    · apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (7:ℕ) ≠ 0)).mp
      rw [mul_pow,power]
      exact_mod_cast u
    · apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : (7:ℕ) ≠ 0)).mp
      rw [mul_pow,power]
      exact_mod_cast v
  have classify (x y : Shape) (hx : x ∈ catalogue) (hy : y ∈ catalogue) :
      ((PairOf x y P Z ∧ gap x y = log 180/3) ∨
        (¬ PairOf x y P Z ∧ gap x y ≤ log 162/3)) ∧
      ((PairOf x y P Q ∧ log (5/3)/3 < excess x y) ∨
        (¬ PairOf x y P Q ∧ excess x y < log (5/3)/3)) := by
    obtain ⟨z,m,e⟩ := book x y hx hy
    obtain ⟨px,lx,ux⟩ := measured x hx
    obtain ⟨py,ly,uy⟩ := measured y hy
    have pz : 0 < (volume (add x y):ℝ) := Nat.cast_pos.mpr z
    constructor
    · let a := max (volume x) (volume y)
      have ap : 0 < (a:ℝ) := px.trans_le (Nat.cast_le.mpr (le_max_left _ _))
      have mx : max (score x) (score y) = log a/3 := by
        unfold score a
        rcases le_total (volume x) (volume y) with h|h
        · rw [max_eq_right h,max_eq_right (div_le_div_of_nonneg_right
            (Real.log_le_log px (Nat.cast_le.mpr h)) (by norm_num))]
        rw [max_eq_left h,max_eq_left (div_le_div_of_nonneg_right
          (Real.log_le_log py (Nat.cast_le.mpr h)) (by norm_num))]
      rw [gap,mx,score]
      rcases m with ⟨i,h⟩|⟨i,h⟩
      · have q : (volume (add x y) : ℝ) = 180*(a:ℝ) := by exact_mod_cast h
        exact .inl ⟨i,by rw [q,Real.log_mul (by norm_num) ap.ne']; ring⟩
      have q : (volume (add x y) : ℝ) ≤ 162*(a:ℝ) := by exact_mod_cast h
      have cap := Real.log_le_log pz q
      rw [Real.log_mul (by norm_num) ap.ne'] at cap
      exact .inr ⟨i,by linarith only [cap]⟩
    · have pos : 0 < rate x + rate y := add_pos (Real.exp_pos _) (Real.exp_pos _)
      have l := Real.log_mul (by norm_num : (5/3:ℝ) ≠ 0) (pow_ne_zero 7 pos.ne')
      rw [Real.log_pow] at l
      push_cast at l
      unfold excess score
      rcases e with ⟨i,h⟩|⟨i,h⟩
      · have q : 5*((tick x:ℝ)+tick y+2)^7 < 3*100^7*(volume (add x y):ℝ) := by exact_mod_cast h
        have r := pow_lt_pow_left₀ (show 100*(rate x+rate y) < (tick x:ℝ)+tick y+2 by
          linarith only [ux,uy]) (by positivity) (by decide : (7:ℕ) ≠ 0)
        rw [mul_pow] at r
        have v : (5/3:ℝ)*(rate x+rate y)^7 < volume (add x y) := by linarith only [r,q]
        exact .inl ⟨i,by linarith only [l,Real.log_lt_log (by positivity) v]⟩
      have q : 3*100^7*(volume (add x y):ℝ) < 5*((tick x:ℝ)+tick y)^7 := by exact_mod_cast h
      have r := pow_le_pow_left₀ (by positivity)
        (show (tick x:ℝ)+tick y ≤ 100*(rate x+rate y) by linarith only [lx,ly]) 7
      rw [mul_pow] at r
      have v : (volume (add x y):ℝ) < 5/3*(rate x+rate y)^7 := by linarith only [r,q]
      exact .inr ⟨i,by linarith only [l,Real.log_lt_log pz v]⟩
  have hp : P ∈ catalogue := by decide
  have hq : Q ∈ catalogue := by decide
  have large : log (5/3)/3 < excess P Q := by
    rcases (classify P Q hp hq).2 with ⟨_,h⟩|⟨n,_⟩
    · exact h
    exact (n (.inl ⟨rfl,rfl⟩)).elim
  refine ⟨identify,hp,hq,by decide,?_⟩
  intro x hx y hy
  obtain ⟨g,f⟩ := classify x y hx hy
  have swap : excess Q P = excess P Q := by
    unfold excess
    rw [add_comm (rate Q)]
    rfl
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rcases g with ⟨_,h⟩|⟨_,h⟩
    · exact h.le
    exact h.trans (div_le_div_of_nonneg_right (Real.log_le_log (by norm_num) (by norm_num)) (by norm_num))
  · rcases g with ⟨i,h⟩|⟨i,h⟩
    · exact iff_of_true h i
    exact iff_of_false (h.trans_lt (div_lt_div_of_pos_right
      (Real.log_lt_log (by norm_num) (by norm_num)) (by norm_num))).ne i
  · intro bad
    exact g.elim (fun e => (bad e.1).elim) And.right
  · rcases f with ⟨⟨rfl,rfl⟩|⟨rfl,rfl⟩,_⟩|⟨_,h⟩
    · exact le_rfl
    · exact swap.le
    exact (h.trans large).le
  · rcases f with ⟨i,_⟩|⟨i,h⟩
    · refine iff_of_true ?_ i
      rcases i with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rfl
      exact swap
    exact iff_of_false (h.trans large).ne i
  · exact f.elim (fun h => iff_of_true h.2 h.1) (fun h => iff_of_false h.2.not_gt h.1)

end Proof.Binary.Duel
