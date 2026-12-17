import RectCutRank.Proof.Binary.Model

namespace Proof.Binary.Diagram.Switch

open Proof.Aspect (Shape)

def price (l r : Node) (x : Shape) : ℕ :=
  ((vertical x ^ l.2)^r.2)^4 *
    ((siteProd x ^ l.1)^r.2 * (siteProd x ^ r.1)^l.2) * ((horizontal x ^ l.1)^r.1)^2

def base (l r : Node) (x y : Shape) : Bool :=
  decide (price l l y ≤ price l l x) &&
  decide (price l r y ≤ price l r x) &&
  decide (price r r y ≤ price r r x)

def chosen (l r : Node) (D : Duel) := if base l r D.1 D.2 then D.1 else D.2
def stable (l r : Node) (D : Duel) := base l r D.1 D.2 || base l r D.2 D.1

def compareAt (l r : Node) (X x Y y : Shape) : Bool :=
  decide (price l r Y * price l r x < price l r X * price l r y)

def above (l r : Node) (X x Y y : Shape) : Bool :=
  compareAt l l X x Y y && compareAt l r X x Y y && compareAt r r X x Y y

def beats (l r : Node) (X Y : Duel) : Bool :=
  let z := add X.1 X.2
  let w := add Y.1 Y.2
  (above l r z X.1 w Y.1 || above l r z X.1 w Y.2) &&
  (above l r z X.2 w Y.1 || above l r z X.2 w Y.2)

def same (X Y : Duel) : Bool := decide (X.1 = Y.1) && decide (X.2 = Y.2)
def check (w : Cell) : Bool :=
  let (l,r,X,Y) := w
  decide (0 < l.2 ∧ 0 < r.2 ∧ l.1*r.2 < r.1*l.2) &&
  (decide (X ∈ finalists) && decide (Y ∈ finalists)) &&
  (finalists.all fun T => same T X || same T Y || beats l r X T || beats l r Y T) &&
  (same X Y || ((stable l r X && stable l r Y) && (beats l l X Y && beats r r Y X)))


def first := cells.take 4
def middle := (cells.drop 4).take 4
def last := cells.drop 8

end Proof.Binary.Diagram.Switch
