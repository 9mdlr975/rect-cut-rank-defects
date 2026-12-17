import RectCutRank.Proof.Binary.Model

namespace Proof.Binary.Diagram.Envelope

open Proof.Aspect (Shape)

def zero : Node := (0,1)
def one : Node := (1,1)
def twoThirds : Node := (2,3)
def top : Node := (3,2)

def price (l r : Node) (x : Shape) : ℕ :=
  (vertical x ^ (l.2*r.2))^4 * (siteProd x ^ (l.1*r.2) * siteProd x ^ (r.1*l.2)) *
    (horizontal x ^ (l.1*r.1))^2

-- Compare the two branch quotients after clearing the positive denominators.
def test (l r : Node) (a x b y : Shape) : Bool :=
  decide (price l r b * price l r x ≤ price l r a * price l r y)

def beat (l r : Node) (a x b y : Shape) : Bool :=
  decide (price l r b * price l r x < price l r a * price l r y)

def curve (l r : Node) (a x b y : Shape) : Bool :=
  test l l a x b y && test l r a x b y && beat r r a x b y

def wins (l r : Node) (candidate rival : Duel) : Bool :=
  let a := add candidate.1 candidate.2
  let b := add rival.1 rival.2
  (curve l r a candidate.1 b rival.1 || curve l r a candidate.1 b rival.2) &&
    (curve l r a candidate.2 b rival.1 || curve l r a candidate.2 b rival.2)

def covered (l r : Node) (D : Duel) : Bool := finalists.any fun F => wins l r F D

def sameBranch (a x b y : Shape) : Bool :=
  decide (vertical a * vertical y = vertical b * vertical x) &&
  decide (horizontal a * horizontal y = horizontal b * horizontal x) &&
  decide (siteProd a * siteProd y = siteProd b * siteProd x)

def related (F D : Duel) : Bool :=
  let a := add F.1 F.2
  let b := add D.1 D.2
  (sameBranch a F.1 b D.1 && sameBranch a F.2 b D.2) ||
    (sameBranch a F.1 b D.2 && sameBranch a F.2 b D.1)

def fiveSixths : Node := (5,6)
def tenNinths : Node := (10,9)

def audit (D : Duel) : Bool :=
  (finalists.any fun F => related F D) || covered zero top D ||
  (covered zero one D && covered one top D) ||
  (covered zero twoThirds D && covered twoThirds top D) ||
  (covered zero fiveSixths D && covered fiveSixths tenNinths D && covered tenNinths top D)

def scan : Bool := catalogue.all fun x => catalogue.all fun y => audit (x,y)

end Proof.Binary.Diagram.Envelope
