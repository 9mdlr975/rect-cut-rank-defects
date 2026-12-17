import RectCutRank.Proof.Binary.Rows

namespace Proof.Binary.Diagram

open Real Set
open Proof.Aspect (Shape)

abbrev Duel := Shape × Shape
abbrev Node := ℕ × ℕ

def finalists : List Duel :=
  [(P,Q), (P,(2,2,2,2,3,2)), ((1,1,2,2,1,2),(2,2,1,1,1,2)), (P,Z),
   ((1,2,1,2,2,2),Q), ((1,1,2,2,1,2),Q)]

def siteProd (x : Shape) : ℕ := x.1 * x.2.1 * x.2.2.1 * x.2.2.2.1
def horizontal (x : Shape) := x.2.2.2.2.1
def vertical (x : Shape) := x.2.2.2.2.2

abbrev Positive (x : Shape) : Prop :=
  let (a,b,c,d,u,v) := x
  0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < u ∧ 0 < v

noncomputable def atNode (u : Node) : ℝ := (u.1 : ℝ) / u.2

noncomputable def quad (u v : ℝ) (x : Shape) :=
  2*log (vertical x) + (u+v)/2*log (siteProd x) + u*v*log (horizontal x)

noncomputable def cost (R : ℝ) (x : Shape) :=
  (1+R-√(1+R^2))/2*log (siteProd x) +
  (√(1+R^2)-R)*log (horizontal x) + (√(1+R^2)-1)*log (vertical x)

noncomputable def gap (R : ℝ) (D : Duel) :=
  cost R (add D.1 D.2) - max (cost R D.1) (cost R D.2)

-- From small t (wide rectangles) to large t (the square).
def a : Duel := (P,Q)
def b : Duel := (P,(2,2,2,2,3,2))
def c : Duel := ((1,1,2,2,1,2),(2,2,1,1,1,2))
def d : Duel := (P,Z)
def e : Duel := ((1,2,1,2,2,2),Q)
def f : Duel := ((1,1,2,2,1,2),Q)

abbrev Cell := Node × Node × Duel × Duel
def cells : List Cell :=
  [((0,1),(1,2),c,c), ((1,2),(3,5),c,f), ((3,5),(2,3),f,f),
   ((2,3),(7,10),f,e), ((7,10),(3,4),e,e), ((3,4),(4,5),e,c),
   ((4,5),(1,1),c,d), ((1,1),(12,11),d,c), ((12,11),(10,9),c,b),
   ((10,9),(23,20),b,b), ((23,20),(15,13),b,a), ((15,13),(3,2),a,a)]

noncomputable def value (t : ℝ) (D : Duel) :=
  quad t t (add D.1 D.2) - max (quad t t D.1) (quad t t D.2)

noncomputable def coord (R : ℝ) := (1+R-√(1+R^2))/(√(1+R^2)-1)

def Phase (w : Cell) : Prop :=
  let (l,r,X,Y) := w
  let u := atNode l
  let v := atNode r
  X ∈ finalists ∧ Y ∈ finalists ∧ u < v ∧
  (∀ t ∈ Icc u v, ∀ T ∈ finalists, T ≠ X → T ≠ Y →
    value t T < max (value t X) (value t Y)) ∧
  (X = Y ∨ ∃ τ ∈ Ioo u v, ∀ t ∈ Icc u v,
    (value t X = value t Y ↔ t = τ) ∧
    (value t X > value t Y ↔ t < τ) ∧
    (value t X < value t Y ↔ τ < t))

noncomputable def inverse (t : ℝ) := 2*(t+1)/(t*(t+2))

end Proof.Binary.Diagram
