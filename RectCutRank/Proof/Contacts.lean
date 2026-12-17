import RectCutRank.Proof.Support

namespace Proof.Square

open Spec Real Ranks

/-- Two matchings followed by the sides AB, CD, BC, DA. -/
def pattern (d : ℝ) : Fin 6 → CutProfile :=
  ![![d,d,d,d,1,d^2], ![d,d,d,d,d^2,1],
    ![d,d,1,1,1,d], ![1,1,d,d,1,d], ![1,d,d,1,d,1], ![d,1,1,d,d,1]]

def profile (L : ℝ) : Fin 6 → CutProfile :=
  ![![L,L,L,L,0,2*L], ![L,L,L,L,2*L,0],
    ![L,L,0,0,0,L], ![0,0,L,L,0,L], ![0,L,L,0,L,0], ![L,0,0,L,L,0]]

noncomputable def functional (L : ℝ) (r : CutProfile) : ℝ :=
  squareEta L * (r 0 + r 1 + r 2 + r 3) + 2 * (r 4 + r 5)

noncomputable def realRanks {K : Type} [Field K] (T : Array4 K) : CutProfile :=
  fun i => flatteningRanks T i

theorem fromCorner {L : ℝ} {X : CutProfile} (rig : Aspect.Rigid X)
    (hc : Corner L (X 0) (X 1) (X 2) (X 3) (X 4) (X 5)) :
    ∃ k, X = profile L k := by
  obtain ⟨someL, a,b,c,_, h|h⟩ := hc
  · obtain ⟨e,f,g⟩ := rig.2.1 h
    rcases a with a|a <;> rcases c with c|c
    · rcases someL with r|r|r|r <;> have hL : L=0 := by linarith only [r,a,c,e,f]
      all_goals
        refine ⟨0, ?_⟩
        funext i
        fin_cases i <;> simp [profile,← e,← f,g,h,a,c,hL]
    · refine ⟨3, ?_⟩
      funext i
      fin_cases i <;> simp [profile,← e,← f,g,h,a,c]
    · refine ⟨2, ?_⟩
      funext i
      fin_cases i <;> simp [profile,← e,← f,g,h,a,c]
    refine ⟨0, ?_⟩
    funext i
    fin_cases i <;> simp [profile,← e,← f,g,h,a,c,two_mul]
  obtain ⟨e,f,g⟩ := rig.2.2 h
  rcases a with a|a <;> rcases b with b|b
  · rcases someL with r|r|r|r <;> have hL : L=0 := by linarith only [r,a,b,e,f]
    all_goals
      refine ⟨1, ?_⟩
      funext i
      fin_cases i <;> simp [profile,← e,← f,g,h,a,b,hL]
  · refine ⟨4, ?_⟩
    funext i
    fin_cases i <;> simp [profile,← e,← f,g,h,a,b]
  · refine ⟨5, ?_⟩
    funext i
    fin_cases i <;> simp [profile,← e,← f,g,h,a,b]
  refine ⟨1, ?_⟩
  funext i
  fin_cases i <;> simp [profile,← e,← f,g,h,a,b,two_mul]

theorem pattern_exp (L : ℝ) (k i : Fin 6) :
    exp (profile L k i) = pattern (exp L) k i := by
  fin_cases k <;> fin_cases i <;> simp [pattern,profile,two_mul,Real.exp_add,pow_two]

theorem contact_eq (L : ℝ) (k : Fin 6) :
    functional L (pattern (exp L) k) = 4*squareD L*squareRate (profile L k) := by
  have law : 2*squareSiteWeight + squareBandWeight = 1 := by unfold squareSiteWeight; ring
  have full : (squareSiteWeight*(L+L+L+L) + squareBandWeight*(2*L))/2 = L := by
    linarith only [congrArg (· * L) law]
  have side : (squareSiteWeight*(L+L) + squareBandWeight*L)/2 = L/2 := by
    linarith only [congrArg (· * L) law]
  have e : exp L = exp (L/2)^2 := by rw [pow_two,← Real.exp_add,add_halves]
  fin_cases k <;>
    simp [functional,pattern,profile,squareRate,squarePrice,full,side,squareD,squareEta,squareM,
      squareZ] <;> rw [e] <;> field_simp <;> ring

variable {K : Type} [Field K] {d : ℕ}

theorem ranked {T : Array4 K} (hd : 0 < d) (ht : ValidArray d T) {k : Fin 6} :
    logProfile T = profile (log d) k ↔ realRanks T = pattern d k := by
  have eq (i) : exp (profile (log d) k i) = pattern d k i := by
    rw [pattern_exp, Real.exp_log (Nat.cast_pos.mpr hd)]
  constructor
  · intro h
    funext i
    exact (expProfile ht i).symm.trans (by rw [h,eq])
  intro h
  funext i
  apply Real.exp_injective
  rw [eq, expProfile ht]
  exact congrFun h i

theorem block_bound (hd : 6 ≤ d) {T : Array4 K} (ht : ValidArray d T) :
    Sharp (∃ k, realRanks T = pattern d k) (functional (log d) (realRanks T))
      (4*squareD (log d)*squareRate (logProfile T)) := by
  have h := support hd ht
  dsimp only [Plane] at h
  simp only [expProfile ht] at h
  apply h.map
  intro hc
  have eq : Aspect.logs (shapeOf (flatteningRanks T)) = logProfile T := by
    funext i
    fin_cases i <;> rfl
  have r := (Aspect.pin.1 d _ (fits ht)).2
  rw [eq] at r
  obtain ⟨k,hk⟩ := fromCorner r hc
  exact ⟨k,(ranked (by omega) ht).mp hk⟩

theorem realize (K : Type) [Field K] (hd : 0 < d) (k : Fin 6) :
    ∃ T : Array4 K, ValidArray d T ∧ realRanks T = pattern d k := by
  have a := wire K d d 1 hd (by decide) le_rfl hd
  have b := wire K d 1 d (by decide) hd hd le_rfl
  have c := wire K d d d hd hd le_rfl le_rfl
  fin_cases k
  · refine ⟨_, c.1, ?_⟩
    funext i
    change (rawRanks (wireTensor K d d) i : ℝ) = _
    rw [wireRanks K d d hd hd]
    fin_cases i <;> simp [pattern,pow_two]
  · refine ⟨_, c.2, ?_⟩
    funext i
    change (rawRanks (turnArray (wireTensor K d d)) i : ℝ) = _
    rw [rotatedRanks K d d hd hd]
    fin_cases i <;> simp [pattern,pow_two]
  · refine ⟨_, a.1, ?_⟩
    funext i
    change (rawRanks (wireTensor K d 1) i : ℝ) = _
    rw [wireRanks K d 1 hd (by decide)]
    fin_cases i <;> simp [pattern,pow_two]
  · refine ⟨_, b.1, ?_⟩
    funext i
    change (rawRanks (wireTensor K 1 d) i : ℝ) = _
    rw [wireRanks K 1 d (by decide) hd]
    fin_cases i <;> simp [pattern,pow_two]
  · refine ⟨_, b.2, ?_⟩
    funext i
    change (rawRanks (turnArray (wireTensor K 1 d)) i : ℝ) = _
    rw [rotatedRanks K 1 d (by decide) hd]
    fin_cases i <;> simp [pattern,pow_two]
  · refine ⟨_, a.2, ?_⟩
    funext i
    change (rawRanks (turnArray (wireTensor K d 1)) i : ℝ) = _
    rw [rotatedRanks K d 1 hd (by decide)]
    fin_cases i <;> simp [pattern,pow_two]

end Proof.Square
