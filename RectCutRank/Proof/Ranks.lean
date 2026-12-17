import RectCutRank.Proof.Chart
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.Choose

/-! Column factorizations, additivity, rank-one rigidity, and the two wire orientations. -/

namespace Proof.Ranks

open Spec Matrix Aspect
open scoped Kronecker

def duo {A B E F : Type} : (A × B ⊕ E × F) → ((A ⊕ E) × (B ⊕ F))
  | .inl (a,b) => (.inl a, .inl b)
  | .inr (e,f) => (.inr e, .inr f)

def trio {B C D F G H : Type} :
    (B × C × D ⊕ F × G × H) → ((B ⊕ F) × (C ⊕ G) × (D ⊕ H))
  | .inl (b,c,d) => (.inl b, .inl c, .inl d)
  | .inr (f,g,h) => (.inr f, .inr g, .inr h)

def SplitFactor {K m n : Type} [Field K] [Fintype m] [Fintype n] (X : Matrix m n K)
    (r : Type) [Fintype r] [DecidableEq r] : Prop :=
  ∃ (A : Matrix m r K) (B : Matrix r n K) (C : Matrix r m K) (D : Matrix n r K),
    X = A * B ∧ C * A = 1 ∧ B * D = 1


variable {K : Type} [Field K]

theorem factor {a b : Type} [Fintype a] [Fintype b] (M : Matrix a b K) :
    SplitFactor M (Fin M.rank) := by
  classical
  let f := Matrix.toLin' M
  let e : LinearMap.range f ≃ₗ[K] (Fin M.rank → K) :=
    LinearEquiv.ofFinrankEq _ _ (by
      rw [Module.finrank_pi, Fintype.card_fin]
      unfold f
      rw [Matrix.toLin'_apply']
      rfl)
  let g := f.range.subtype.comp e.symm.toLinearMap
  let h := e.toLinearMap.comp f.rangeRestrict
  have gin : Function.Injective g := f.range.injective_subtype.comp e.symm.injective
  have hon : Function.Surjective h := e.surjective.comp f.surjective_rangeRestrict
  obtain ⟨l, hl⟩ := g.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr gin)
  obtain ⟨r, hr⟩ := h.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hon)
  have gh : g.comp h = f := by
    ext x i
    simp [g, h]
  refine ⟨LinearMap.toMatrix' g, LinearMap.toMatrix' h, LinearMap.toMatrix' l,
    LinearMap.toMatrix' r, ?_, ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp, gh, LinearMap.toMatrix'_toLin']
  · rw [← LinearMap.toMatrix'_comp, hl, LinearMap.toMatrix'_id]
  · rw [← LinearMap.toMatrix'_comp, hr, LinearMap.toMatrix'_id]

theorem measure {a b i : Type} [Fintype a] [Fintype b] [Fintype i] [DecidableEq i]
    {M : Matrix a b K} (h : SplitFactor M i) : M.rank = Fintype.card i := by
  classical
  obtain ⟨A, B, C, D, e, ca, bd⟩ := h
  have one : C * M * D = 1 := by
    rw [e, ← Matrix.mul_assoc, ca, Matrix.one_mul, bd]
  apply le_antisymm
  · rw [e]
    exact (rank_mul_le_left A B).trans A.rank_le_card_width
  · rw [← Matrix.rank_one (R := K), ← one]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
-- Delete mixed columns by showing equality of column spans. No nonempty index hypotheses.

theorem retain {K I J J' : Type} [Field K] [Fintype I] [Fintype J] [Fintype J']
    (M : Matrix I J K) (f : J' → J) (covers : ∀ j, (∀ i, M i j = 0) ∨ ∃ k, f k = j) :
    M.rank = (M.submatrix id f).rank := by
  classical
  refine le_antisymm ?_ (M.rank_submatrix_le id f)
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  rcases covers j with z | ⟨k, rfl⟩
  · rw [show M.col j = 0 from funext z]
    exact Submodule.zero_mem _
  · exact Submodule.subset_span ⟨k, rfl⟩

theorem trim {K I J I' J' : Type} [Field K] [Fintype I] [Fintype J] [Fintype I'] [Fintype J']
    (M : Matrix I J K) (r : I' → I) (c : J' → J)
    (rows : ∀ i, (∀ j, M i j = 0) ∨ ∃ k, r k = i)
    (cols : ∀ j, (∀ i, M i j = 0) ∨ ∃ k, c k = j) :
    M.rank = (M.submatrix r c).rank := by
  classical
  rw [retain M c cols, ← Matrix.rank_transpose (M.submatrix id c),
    ← Matrix.rank_transpose (M.submatrix r c)]
  exact retain (M.submatrix id c).transpose r (fun i =>
    (rows i).imp_left fun h j => h (c j))

theorem blocks {K m n p q : Type} [Field K] [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    (X : Matrix m n K) (Y : Matrix p q K) :
    (Matrix.fromBlocks X 0 0 Y).rank = X.rank + Y.rank := by
  classical
  obtain ⟨A, B, C, D, ex, ca, bd⟩ := factor X
  obtain ⟨U, V, W, Z, ey, wu, vz⟩ := factor Y
  have hs : SplitFactor (fromBlocks X 0 0 Y) (Fin X.rank ⊕ Fin Y.rank) := by
    refine ⟨fromBlocks A 0 0 U, fromBlocks B 0 0 V, fromBlocks C 0 0 W,
      fromBlocks D 0 0 Z, ?_, ?_, ?_⟩
    · simp [fromBlocks_multiply, ← ex, ← ey]
    · simp [fromBlocks_multiply, ca, wu, fromBlocks_one]
    · simp [fromBlocks_multiply, bd, vz, fromBlocks_one]
  simpa only [Fintype.card_sum, Fintype.card_fin] using measure hs

theorem rotated {K A B C D E F G H : Type} [Field K]
    (X : A → B → C → D → K) (Y : E → F → G → H → K) :
    turnArray (blockSum X Y) = blockSum (turnArray X) (turnArray Y) := by
  classical
  funext b c d a
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem singles {K A B C D E F G H : Type} [Field K] [Fintype A] [Fintype B] [Fintype C]
    [Fintype D] [Fintype E] [Fintype F] [Fintype G] [Fintype H]
    (X : A → B → C → D → K) (Y : E → F → G → H → K) :
    (oneCut (blockSum X Y)).rank = (oneCut X).rank + (oneCut Y).rank := by
  classical
  have sub : (oneCut (blockSum X Y)).submatrix id trio =
      Matrix.fromBlocks (oneCut X) 0 0 (oneCut Y) := by
    apply Matrix.ext
    rintro (a|e) (⟨b,c,d⟩|⟨f,g,h⟩) <;> rfl
  rw [← blocks, ← sub]
  apply retain
  rintro ⟨b|f, c|g, d|h⟩
  · exact .inr ⟨.inl (b,c,d), rfl⟩
  · left; rintro (a|e) <;> rfl
  · left; rintro (a|e) <;> rfl
  · left; rintro (a|e) <;> rfl
  · left; rintro (a|e) <;> rfl
  · left; rintro (a|e) <;> rfl
  · left; rintro (a|e) <;> rfl
  · exact .inr ⟨.inr (f,g,h), rfl⟩

theorem pairs {K A B C D E F G H : Type} [Field K] [Fintype A] [Fintype B] [Fintype C]
    [Fintype D] [Fintype E] [Fintype F] [Fintype G] [Fintype H]
    (X : A → B → C → D → K) (Y : E → F → G → H → K) :
    (twoCut (blockSum X Y)).rank = (twoCut X).rank + (twoCut Y).rank := by
  classical
  have sub : (twoCut (blockSum X Y)).submatrix duo duo =
      Matrix.fromBlocks (twoCut X) 0 0 (twoCut Y) := by
    apply Matrix.ext
    rintro (⟨a,b⟩|⟨e,f⟩) (⟨c,d⟩|⟨g,h⟩) <;> rfl
  rw [← blocks, ← sub]
  apply trim
  · rintro ⟨a|e,b|f⟩
    · exact .inr ⟨.inl (a,b), rfl⟩
    · left; rintro ⟨c|g,d|h⟩ <;> rfl
    · left; rintro ⟨c|g,d|h⟩ <;> rfl
    · exact .inr ⟨.inr (e,f), rfl⟩
  · rintro ⟨c|g,d|h⟩
    · exact .inr ⟨.inl (c,d), rfl⟩
    · left; rintro ⟨a|e,b|f⟩ <;> rfl
    · left; rintro ⟨a|e,b|f⟩ <;> rfl
    · exact .inr ⟨.inr (g,h), rfl⟩

theorem addCuts {K A B C D E F G H : Type} [Field K] [Fintype A] [Fintype B] [Fintype C]
    [Fintype D] [Fintype E] [Fintype F] [Fintype G] [Fintype H]
    (X : A → B → C → D → K) (Y : E → F → G → H → K) (i : Fin 6) :
    rawRanks (blockSum X Y) i = rawRanks X i + rawRanks Y i := by
  classical
  unfold rawRanks
  simp only [rotated, singles, pairs]
  fin_cases i <;> rfl

theorem positive {K A B : Type} [Field K] [Fintype A] [Fintype B] {M : Matrix A B K}
    (i : A) (j : B) (h : M i j ≠ 0) : 0 < M.rank := by
  classical
  apply Nat.pos_of_ne_zero
  intro hz
  have e : M.mulVecLin = 0 := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hz)
  have z : M = 0 := Matrix.toLin'.injective (by rw [Matrix.toLin'_apply', e, map_zero])
  exact h (by rw [z]; rfl)

theorem combineRanks (X Y : Array4 K) (i : Fin 6) :
    flatteningRanks (combine X Y) i = flatteningRanks X i + flatteningRanks Y i := by
  classical
  obtain ⟨A,B,C,D,a,b,c,d,X⟩ := X
  obtain ⟨E,F,G,H,e,f,g,h,Y⟩ := Y
  exact @addCuts K A B C D E F G H _ a b c d e f g h X Y i

theorem project {K A B : Type} [Field K] [Fintype A] [Fintype B] (M : Matrix A B K) :
    ∃ (P : Matrix A (Fin M.rank) K) (Q : Matrix (Fin M.rank) A K), P * (Q * M) = M := by
  classical
  let f := Matrix.toLin' M
  let e : LinearMap.range f ≃ₗ[K] (Fin M.rank → K) :=
    LinearEquiv.ofFinrankEq _ _ (by
      rw [Module.finrank_pi, Fintype.card_fin]
      unfold f
      rw [Matrix.toLin'_apply']
      rfl)
  let g := f.range.subtype.comp e.symm.toLinearMap
  have gin : Function.Injective g := f.range.injective_subtype.comp e.symm.injective
  obtain ⟨l, hl⟩ := g.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr gin)
  have hf (x) : g (e (f.rangeRestrict x)) = f x := by simp [g]
  have fix : g.comp (l.comp f) = f := by
    apply LinearMap.ext
    intro x
    change g (l (f x)) = f x
    rw [← hf x]
    exact congrArg g (congrArg (fun m => m (e (f.rangeRestrict x))) hl)
  refine ⟨LinearMap.toMatrix' g, LinearMap.toMatrix' l, ?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix']
  exact fix

theorem three {K A B C : Type} [Field K] [Fintype A] [Fintype B] [Fintype C]
    (T : A → B → C → K) :
    (cubeMatrix T).rank ≤ (cubeMatrix fun b c a => T a b c).rank * (cubeMatrix fun c a b => T a b c).rank := by
  classical
  let Y := cubeMatrix fun b c a => T a b c
  let Z := cubeMatrix fun c a b => T a b c
  obtain ⟨P, Q, py⟩ := project Y
  obtain ⟨R, S, rz⟩ := project Z
  let J := Fin Y.rank × Fin Z.rank
  let U : Matrix A J K := Matrix.of fun a ij => ∑ b, Q ij.1 b * (S * Z) ij.2 (a, b)
  let V : Matrix J (B × C) K := Matrix.of fun ij bc => P bc.1 ij.1 * R bc.2 ij.2
  have recover (a : A) (i : Fin Y.rank) (c : C) :
      ∑ j, R c j * U a (i,j) = (Q * Y) i (c,a) := by
    simp only [U, Matrix.of_apply, Finset.mul_sum]
    rw [Finset.sum_comm, Matrix.mul_apply (M := Q)]
    refine Finset.sum_congr rfl ?_
    intro b _
    calc
      _ = Q i b * ∑ j, R c j * (S * Z) j (a,b) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
      _ = _ := by rw [← Matrix.mul_apply, rz]; rfl
  have fac : cubeMatrix T = U * V := by
    apply Matrix.ext
    rintro a ⟨b,c⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    calc
      _ = (P * (Q * Y)) b (c,a) := by rw [py]; rfl
      _ = _ := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [← recover, Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro j _
        change P b i * (R c j * U a (i,j)) = U a (i,j) * (P b i * R c j)
        ac_rfl
  rw [fac]
  refine (Matrix.rank_mul_le_left U V).trans (U.rank_le_card_width.trans ?_)
  unfold J
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

theorem tri {K A B C : Type} [Field K] [Fintype A] [Fintype B] [Fintype C]
    (T : A → B → C → K) :
    Bounds (cubeMatrix T).rank (cubeMatrix fun b c a => T a b c).rank (cubeMatrix fun c a b => T a b c).rank :=
  ⟨three T, by rw [Nat.mul_comm]; exact three (fun b c a => T a b c),three (fun c a b => T a b c)⟩

theorem face {K A B C D : Type} [Field K] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (X : A → B → C → D → K) :
    Bounds (oneCut X).rank (oneCut (turnArray X)).rank (twoCut X).rank := by
  classical
  have h := tri (fun i j (kl : C × D) => X i j kl.1 kl.2)
  have left : (cubeMatrix (fun j (kl : C × D) i => X i j kl.1 kl.2)).rank =
      (oneCut (turnArray X)).rank :=
    Matrix.rank_submatrix (oneCut (turnArray X)) (Equiv.refl B) (Equiv.prodAssoc C D A)
  have right : (cubeMatrix (fun (kl : C × D) i j => X i j kl.1 kl.2)).rank =
      (twoCut X).rank := Matrix.rank_transpose (twoCut X)
  rw [left, right] at h
  exact h

theorem opposite {K A B C D : Type} [Field K] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (X : A → B → C → D → K) :
    (twoCut (turnArray (turnArray X))).rank = (twoCut X).rank := Matrix.rank_transpose (twoCut X)
-- Select an actual column basis of AB|CD. The B slices of each
-- selected column factor through the other balanced flattening.

theorem crossing {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (X : A → B → C → D → K) :
    (oneCut X).rank ≤ (twoCut X).rank * (twoCut (turnArray X)).rank := by
  classical
  let U := twoCut X
  let V := twoCut (turnArray X)
  obtain ⟨J,f,inj,span,lin⟩ := exists_linearIndependent' K U.col
  let : Fintype J := Fintype.ofInjective f inj
  have count : Fintype.card J = U.rank := by
    rw [Matrix.rank_eq_finrank_span_cols,← span,finrank_span_eq_card lin]
  have col (cd : C × D) : U.col cd ∈ Submodule.span K (Set.range (U.col ∘ f)) :=
    span.symm ▸ Submodule.subset_span ⟨cd,rfl⟩
  choose g hg using fun cd => (Submodule.mem_span_range_iff_exists_fun K).mp (col cd)
  obtain ⟨P,Q,_,_,eq,_,_⟩ := factor V
  let M : Matrix A (J × Fin V.rank) K := Matrix.of fun a ij => Q ij.2 ((f ij.1).2,a)
  let N : Matrix (J × Fin V.rank) (B × C × D) K :=
    Matrix.of fun ij bcd => g bcd.2 ij.1 * P (bcd.1,(f ij.1).1) ij.2
  have fac : oneCut X = M*N := by
    apply Matrix.ext
    rintro a ⟨b,c,d⟩
    rw [Matrix.mul_apply,Fintype.sum_prod_type]
    change U.col (c,d) (a,b) = _
    rw [← hg,Finset.sum_apply]
    refine Finset.sum_congr rfl ?_
    intro i _
    change g (c,d) i * V (b,(f i).1) ((f i).2,a) = _
    conv_lhs => rw [eq]
    rw [Matrix.mul_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by simp only [M,N,Matrix.of_apply]; ac_rfl
  rw [fac]
  refine (rank_mul_le_left M N).trans (M.rank_le_card_width.trans ?_)
  rw [Fintype.card_prod,count,Fintype.card_fin]

theorem tensorRank {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (P : Matrix A B K) (Q : Matrix C D K) :
    (P ⊗ₖ Q).rank = P.rank * Q.rank := by
  classical
  obtain ⟨U,V,S,T,h,e,f⟩ := factor P
  obtain ⟨W,Z,R,H,g,k,l⟩ := factor Q
  have hs : SplitFactor (P ⊗ₖ Q) (Fin P.rank × Fin Q.rank) := by
    refine ⟨U ⊗ₖ W,V ⊗ₖ Z,S ⊗ₖ R,T ⊗ₖ H,?_,?_,?_⟩
    · rw [← Matrix.mul_kronecker_mul,← h,← g]
    · rw [← Matrix.mul_kronecker_mul,e,k,Matrix.one_kronecker_one]
    · rw [← Matrix.mul_kronecker_mul,f,l,Matrix.one_kronecker_one]
  simpa only [Fintype.card_prod,Fintype.card_fin] using measure hs

theorem productRule {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (T : A → B → C → D → K) (ne : ∃ a b c d, T a b c d ≠ 0) (h : (twoCut T).rank = 1) :
    (twoCut (turnArray T)).rank = (oneCut T).rank * (oneCut (turnArray (turnArray T))).rank := by
  classical
  have h1 := factor (twoCut T)
  rw [h] at h1
  obtain ⟨U,V,_,_,e,_,_⟩ := h1
  let P : Matrix A B K := Matrix.of fun i j => U (i,j) 0
  let Q : Matrix C D K := Matrix.of fun k l => V 0 (k,l)
  have x (a b c d) : T a b c d = P a b * Q c d := by
    have h := congrArg (fun M : Matrix (A × B) (C × D) K => M (a,b) (c,d)) e
    simpa [twoCut,Matrix.mul_apply,P,Q] using h
  obtain ⟨a,b,c,d,ne⟩ := ne
  rw [x] at ne
  obtain ⟨pn,qn⟩ := mul_ne_zero_iff.mp ne
  have each {E F G H : Type} [Fintype E] [Fintype F] [Fintype G] [Fintype H]
      (Y : E → F → G → H → K) (M : Matrix E F K) (N : Matrix G H K)
      (v : ∀ i j k l, Y i j k l = M i j * N k l) (g h) (w : N g h ≠ 0) :
      (oneCut Y).rank = M.rank := by
    let B : Matrix (Fin 1) (G × H) K := Matrix.of fun _ t => N t.1 t.2
    have small : B.rank = 1 := le_antisymm
      (B.rank_le_card_height.trans_eq (Fintype.card_fin 1))
      (positive (M := B) 0 (g,h) w)
    have eq : oneCut Y = (M ⊗ₖ B).submatrix (Equiv.prodUnique E (Fin 1)).symm
        (Equiv.refl (F × G × H)) := by
      ext i j
      exact v i j.1 j.2.1 j.2.2
    rw [eq,Matrix.rank_submatrix,tensorRank,small,Nat.mul_one]
  have rest : twoCut (turnArray T) =
      (P.transpose ⊗ₖ Q).submatrix (Equiv.refl (B × C)) (Equiv.prodComm D A) := by
    ext i j
    exact x j.2 i.1 i.2 j.1
  rw [rest,Matrix.rank_submatrix,tensorRank,Matrix.rank_transpose,each T P Q x c d qn,
    each (turnArray (turnArray T)) Q P (fun i j k l => (x k l i j).trans (mul_comm _ _)) a b pn]

def shapeOf (r : RankTuple) : Shape := (r 0, r 1, r 2, r 3, r 4, r 5)

theorem general {K : Type} [Field K] {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (n : ℕ) (X : A → B → C → D → K)
    (ha : Fintype.card A ≤ n) (hb : Fintype.card B ≤ n)
    (hc : Fintype.card C ≤ n) (hd : Fintype.card D ≤ n)
    (hn : ∃ a b c d, X a b c d ≠ 0) : Fits n (shapeOf (rawRanks X)) := by
  classical
  obtain ⟨a,b,c,d,ne⟩ := hn
  have u := face (turnArray (turnArray X))
  have v := face (turnArray (turnArray (turnArray X)))
  rw [opposite] at u
  rw [opposite (turnArray X)] at v
  have f := productRule (turnArray X) ⟨b,c,d,a,ne⟩
  rw [opposite X] at f
  exact ⟨positive (M := oneCut X) a (b,c,d) ne,
    positive (M := oneCut (turnArray X)) b (c,d,a) ne,
    positive (M := oneCut (turnArray (turnArray X))) c (d,a,b) ne,
    positive (M := oneCut (turnArray (turnArray (turnArray X)))) d (a,b,c) ne,
    (oneCut X).rank_le_card_height.trans ha,(oneCut (turnArray X)).rank_le_card_height.trans hb,
    (oneCut (turnArray (turnArray X))).rank_le_card_height.trans hc,
    (oneCut (turnArray (turnArray (turnArray X)))).rank_le_card_height.trans hd,
    face X,u,face (turnArray X),v,productRule X ⟨a,b,c,d,ne⟩,f⟩

theorem fits {d : ℕ} {T : Array4 K} (h : ValidArray d T) :
    Fits d (shapeOf (flatteningRanks T)) := by
  obtain ⟨A,B,C,D,a,b,c,e,U⟩ := T
  let _ : Fintype A := a
  let _ : Fintype B := b
  let _ : Fintype C := c
  let _ : Fintype D := e
  change ValidInput d U at h
  exact general d U h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 h.1

theorem rankPos {d : ℕ} {T : Array4 K} (h : ValidArray d T) (i : Fin 6) :
    0 < flatteningRanks T i := by
  obtain ⟨a,b,c,e,_,_,_,_,u,_,v,_⟩ := fits h
  have p : 0 < flatteningRanks T 4 := Nat.pos_of_ne_zero fun z => by
    have f := u.1
    rw [z,mul_zero] at f
    exact a.not_ge f
  have q : 0 < flatteningRanks T 5 := Nat.pos_of_ne_zero fun z => by
    have f := v.1
    rw [z,mul_zero] at f
    exact b.not_ge f
  fin_cases i
  · exact a
  · exact b
  · exact c
  · exact e
  · exact p
  exact q

theorem expProfile {d : ℕ} {T : Array4 K} (h : ValidArray d T) (i : Fin 6) :
    Real.exp (logProfile T i) = (flatteningRanks T i : ℝ) :=
  Real.exp_log (Nat.cast_pos.mpr (rankPos h i))

variable (K)

theorem first (m n : ℕ) (hn : 0 < n) : (oneCut (wireTensor K m n)).rank = m := by
  classical
  let j : Fin n := ⟨0,hn⟩
  let M := oneCut (wireTensor K m n)
  have eq : M.submatrix id (fun a => (a,j,j)) = 1 := by
    ext a b
    simp [M,oneCut,cubeMatrix,wireTensor,Matrix.one_apply]
  have le := M.rank_submatrix_le id (fun a => (a,j,j))
  rw [eq,Matrix.rank_one,Fintype.card_fin] at le
  exact le_antisymm (M.rank_le_card_height.trans (Fintype.card_fin _).le) le

theorem second (m n : ℕ) (hn : 0 < n) : (oneCut (turnArray (wireTensor K m n))).rank = m := by
  classical
  let j : Fin n := ⟨0,hn⟩
  let M := oneCut (turnArray (wireTensor K m n))
  have eq : M.submatrix id (fun a => (j,j,a)) = 1 := by
    ext a b
    simp [M,oneCut,cubeMatrix,turnArray,wireTensor,Matrix.one_apply,eq_comm]
  have le := M.rank_submatrix_le id (fun a => (j,j,a))
  rw [eq,Matrix.rank_one,Fintype.card_fin] at le
  exact le_antisymm (M.rank_le_card_height.trans (Fintype.card_fin _).le) le

theorem low (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    (twoCut (wireTensor K m n)).rank = 1 := by
  classical
  let M := twoCut (wireTensor K m n)
  let w (q : ℕ) (ij : Fin q × Fin q) : K := if ij.1 = ij.2 then 1 else 0
  have eq : M = Matrix.vecMulVec (w m) (w n) := by
    apply Matrix.ext
    rintro ⟨a,b⟩ ⟨c,d⟩
    by_cases ab : a=b <;> by_cases cd : c=d <;>
      simp [M,twoCut,wireTensor,w,Matrix.vecMulVec_apply,ab,cd]
  let i : Fin m := ⟨0,hm⟩
  let j : Fin n := ⟨0,hn⟩
  have pos : 0 < M.rank := positive (M := M) (i,i) (j,j)
    (by simp [M,twoCut,wireTensor])
  change M.rank = 1
  exact le_antisymm (eq.symm ▸ Matrix.rank_vecMulVec_le (w m) (w n)) pos

theorem high (m n : ℕ) :
    (twoCut (turnArray (wireTensor K m n))).rank = m*n := by
  classical
  have eq : twoCut (turnArray (wireTensor K m n)) =
      (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) K).submatrix
        (Equiv.refl _) (Equiv.prodComm _ _) := by
    apply Matrix.ext
    rintro ⟨b,c⟩ ⟨d,a⟩
    simp [twoCut,turnArray,wireTensor,Matrix.one_apply,Prod.ext_iff,eq_comm]
  rw [eq,Matrix.rank_submatrix,Matrix.rank_one,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]

theorem twice (m n : ℕ) : turnArray (turnArray (wireTensor K m n)) = wireTensor K n m := by
  classical
  funext c d a b
  simp [turnArray,wireTensor,and_comm]

theorem wireRanks (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    rawRanks (wireTensor K m n) = ![m,m,n,n,1,m*n] := by
  classical
  unfold rawRanks
  rw [twice, first K m n hn, second K m n hn, first K n m hm, second K n m hm, low K m n hm hn, high]

theorem rotatedRanks (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    rawRanks (turnArray (wireTensor K m n)) = ![m,n,n,m,m*n,1] := by
  classical
  unfold rawRanks
  simp only [twice,first K n m hm,first K m n hn,second K n m hm,second K m n hn,low K n m hn hm,high]

theorem wire (n i j : ℕ) (ip : 0 < i) (jp : 0 < j) (il : i ≤ n) (jl : j ≤ n) :
    ValidArray n (pack (wireTensor K i j)) ∧ ValidArray n (pack (turnArray (wireTensor K i j))) := by
  classical
  have ne : wireTensor K i j ⟨0,ip⟩ ⟨0,ip⟩ ⟨0,jp⟩ ⟨0,jp⟩ ≠ 0 := by simp [wireTensor]
  constructor
  · change ValidInput n (wireTensor K i j)
    refine ⟨⟨_,_,_,_,ne⟩,?_⟩
    simp only [Fintype.card_fin]
    exact ⟨il,il,jl,jl⟩
  change ValidInput n (turnArray (wireTensor K i j))
  refine ⟨⟨⟨0,ip⟩,⟨0,jp⟩,⟨0,jp⟩,⟨0,ip⟩,ne⟩,?_⟩
  simp only [Fintype.card_fin]
  exact ⟨il,jl,jl,il⟩


end Proof.Ranks
