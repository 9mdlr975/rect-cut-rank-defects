import RectCutRank.Proof.Stretch23.Extend
import RectCutRank.Proof.IntegerWinner

namespace Proof.Cutoff

open Spec Real Aspect Set

/-- Once the low bands have rank one the profiles are genuine products.
Use the larger of the two horizontal wire lengths as the first coordinate. -/
theorem orient {L : ℝ} (big : log 23 ≤ L) {x y : CutProfile}
    (ax : RectRealFaceRelaxation L x) (ay : RectRealFaceRelaxation L y)
    (ix : Rigid x) (iy : Rigid y) (dir : y 5 ≤ x 5)
    (win : W L (log 2) ≤ E_2 2 x y) : Winner L x y := by
  obtain ⟨lo,hi,budget⟩ := locate big ax ay dir win
  have xp := (band_bounds ax).1
  have ytop := (band_bounds ay).2.1
  have yp := (band_bounds ay).2.2.1
  have u := unit_of_small (ix.1 4) (by linarith only [budget,ytop,yp])
  have v := unit_of_small (iy.1 5) (by linarith only [budget,ytop,xp])
  obtain ⟨xy,zw,z⟩ := ix.2.1 u
  obtain ⟨be,ec,r⟩ := iy.2.2 v
  let a := max (x 0) (x 2)
  let k := min (x 0) (x 2)
  let b := y 0
  let e := y 1
  have xform : x = row (x 0) (x 2) := by
    funext i
    fin_cases i <;> simp [row,u,← xy,← zw,z]
  have yform : y = other b e := by
    funext i
    fin_cases i <;> simp [other,b,e,v,← be,← ec,r]
  have order : (x = row a k ∨ x = row k a) ∧ (∃ n : ℕ, exp k = n) ∧ x 5 = a+k := by
    unfold a k
    rcases le_total (x 0) (x 2) with h|h
    · rw [max_eq_right h,min_eq_left h]
      exact ⟨.inr xform,ix.1 _,z.trans (add_comm _ _)⟩
    rw [max_eq_left h,min_eq_right h]
    exact ⟨.inl xform,ix.1 _,z⟩
  have eq : E_2 2 x y = chart a k b e := by
    rw [yform]
    rcases order.1 with h|h
    · rw [h,row_value]
    rw [h,row_value,row_flip]
  have a1 : a ≤ L := max_le ax.1.1.2 ax.1.2.2.1.2
  have ka : k ≤ a := min_le_max
  have b1 : b ≤ L := ay.1.1.2
  have e1 : e ≤ L := ay.1.2.1.2
  have near : 2*L-(b+e) < log 2 := by unfold b e; linarith only [budget,u,v,r]
  rw [order.2.2,v,sub_zero] at lo hi
  obtain ⟨aa,kk,bb,ee⟩ := chart_rigid big a1 ka b1 e1 near lo hi order.2.1 (win.trans_eq eq)
  exact ⟨by simpa only [aa,kk] using order.1,by simpa only [bb,ee] using yform⟩

theorem winner_value {L : ℝ} {x y : CutProfile} (w : Winner L x y) :
    E_2 2 x y = W L (log 2) := by
  rcases w with ⟨rfl|rfl,rfl⟩
  · exact row_value _ _ _ _
  rw [row_value,row_flip]
  rfl

theorem classify {L : ℝ} (big : log 23 ≤ L) {x y : CutProfile}
    (ax : RectRealFaceRelaxation L x) (ay : RectRealFaceRelaxation L y)
    (ix : Rigid x) (iy : Rigid y) :
    E_2 2 x y ≤ W L (log 2) ∧
      (E_2 2 x y = W L (log 2) ↔ Winner L x y ∨ Winner L y x) := by
  have sym := (localize.1 x y).2
  have finish (h : W L (log 2) ≤ E_2 2 x y) : Winner L x y ∨ Winner L y x := by
    rcases le_total (y 5) (x 5) with a|b
    · exact .inl (orient big ax ay ix iy a h)
    exact .inr (orient big ay ax iy ix b (h.trans_eq sym))
  have back (h : Winner L x y ∨ Winner L y x) : E_2 2 x y = W L (log 2) :=
    h.elim winner_value fun r => sym.trans (winner_value r)
  exact ⟨le_of_not_gt (fun h => h.ne (back (finish h.le)).symm),fun e => finish e.ge,back⟩

theorem solve {d : ℕ} (hd : 23 ≤ d) {X Y : Shape} (hx : Fits d X) (hy : Fits d Y) :
    E_2 2 (logs X) (logs Y) ≤ W (log d) (log 2) ∧
    (E_2 2 (logs X) (logs Y) = W (log d) (log 2) ↔
      Winner (log d) (logs X) (logs Y) ∨ Winner (log d) (logs Y) (logs X)) := by
  obtain ⟨x,i⟩ := pin.1 _ _ hx
  obtain ⟨y,j⟩ := pin.1 _ _ hy
  exact classify (Real.log_le_log (by norm_num) (by exact_mod_cast hd)) x y i j

theorem relaxed {L : ℝ} (big : log 23 ≤ L) :
    ∃ x y : CutProfile, RectRealFaceRelaxation L x ∧ RectRealFaceRelaxation L y ∧
      W L (log 2)+1/200000 < E_2 2 x y := by
  let c := log 2+1/100
  have lp : 0 ≤ L := by linarith only [big,log23_three]
  have p : 0 ≤ c := by unfold c; linarith only [log_two.1]
  have f : c ≤ L := by unfold c; linarith only [log_two.2,big,log23_three]
  refine ⟨row L c,other L L,?_,?_,?_⟩
  · have same (v : ℝ) (pos : 0 ≤ v) : Face v v 0 := by
      unfold Face
      rw [sub_self,abs_zero]
      exact ⟨le_rfl,add_nonneg pos pos⟩
    have ab : |L-c| ≤ L+c := abs_le.mpr ⟨by linarith only [lp],by linarith only [p]⟩
    have ba : |c-L| ≤ L+c := (abs_sub_comm c L).le.trans ab
    exact ⟨⟨⟨lp,le_rfl⟩,⟨lp,le_rfl⟩,⟨p,f⟩,⟨p,f⟩⟩,same L lp,same c p,
      ⟨ab,le_rfl⟩,⟨ba,(add_comm L c).le⟩⟩
  · simp [RectRealFaceRelaxation,Sites,Face,other,lp]
  rw [row_value]
  exact real_margin big

end Proof.Cutoff
