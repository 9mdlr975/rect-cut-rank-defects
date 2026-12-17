import RectCutRank.Proof.Ranks

namespace Proof.Binary

open Spec Ranks
open Proof.Aspect (Shape Fits Bounds)

/-- Inverse of the product representation of the six ordered cut ranks. -/
def tuple (p : Shape) : RankTuple :=
  ![p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2.1,p.2.2.2.2.2]

theorem tuple_shape (r : RankTuple) : tuple (shapeOf r) = r := by
  funext i
  fin_cases i <;> rfl

theorem shape_tuple (p : Shape) : shapeOf (tuple p) = p := rfl

theorem shape_inj {r s : RankTuple} : shapeOf r = shapeOf s ↔ r = s :=
  (Function.LeftInverse.injective tuple_shape).eq_iff

-- In order A, B, C, D, AB|CD, BC|DA.
def catalogue : List Shape :=
  [(1,1,1,1,1,1),
   (1,1,2,2,1,2),
   (1,2,1,2,2,2),
   (1,2,2,1,2,1),
   (1,2,2,2,2,2),
   (2,1,1,2,2,1),
   (2,1,2,1,2,2),
   (2,1,2,2,2,2),
   (2,2,1,1,1,2),
   (2,2,1,2,2,2),
   (2,2,2,1,2,2),
   (2,2,2,2,1,4),
   (2,2,2,2,2,2),
   (2,2,2,2,2,3),
   (2,2,2,2,2,4),
   (2,2,2,2,3,2),
   (2,2,2,2,3,3),
   (2,2,2,2,3,4),
   (2,2,2,2,4,1),
   (2,2,2,2,4,2),
   (2,2,2,2,4,3),
   (2,2,2,2,4,4)]

def add (x y : Shape) : Shape :=
  let (a,b,c,d,u,v) := x
  let (e,f,g,h,w,z) := y
  (a+e,b+f,c+g,d+h,u+w,v+z)

def P : Shape := (2,2,2,2,1,4)
def Q : Shape := (2,2,2,2,4,1)
def Z : Shape := (2,2,2,2,4,2)


theorem map_catalogue : catalogue.map tuple = binaryCatalogue := rfl

theorem catalogue_iff (r : RankTuple) : shapeOf r ∈ catalogue ↔ r ∈ binaryCatalogue := by
  rw [← map_catalogue,List.mem_map]
  exact ⟨fun h => ⟨_,h,tuple_shape r⟩,fun ⟨p,h,e⟩ => e ▸ (show shapeOf (tuple p) ∈ catalogue from h)⟩

theorem shape_add (r s : RankTuple) : shapeOf (rankAdd r s) = add (shapeOf r) (shapeOf s) := rfl

theorem combine_eq {K : Type} [Field K] (X Y : Array4 K) :
    flatteningRanks (combine X Y) = rankAdd (flatteningRanks X) (flatteningRanks Y) :=
  funext (combineRanks X Y)

theorem gap_eq {K : Type} [Field K] (R : ℝ) (X Y : Array4 K) :
    G_2_array R X Y = tupleMaxGap R (flatteningRanks X) (flatteningRanks Y) := by
  unfold G_2_array logProfile
  rw [combine_eq]
  rfl

def passes (x : Shape) : Bool :=
  let (a,b,c,d,u,v) := x
  decide (0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ a ≤ 2 ∧ b ≤ 2 ∧ c ≤ 2 ∧ d ≤ 2) &&
    decide (Bounds a b u ∧ Bounds c d u) && decide (Bounds b c v ∧ Bounds d a v) &&
    decide ((u = 1 → v = a*c) ∧ (v = 1 → u = b*d))

def covered (x : Shape) : Bool := !passes x || decide (x ∈ catalogue)

end Proof.Binary
