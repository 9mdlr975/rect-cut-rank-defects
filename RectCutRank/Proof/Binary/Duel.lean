import RectCutRank.Proof.Binary.Rows

namespace Proof.Binary.Duel

open Real
open Proof.Aspect (Shape)

-- The Crofton weights at side lengths 4/3 and 1 are (1,1,1,1,1,2)/3.
def volume (x : Shape) :=
  let (a,b,c,d,u,v) := x
  a*b*c*d*u*v^2

noncomputable def score (x : Shape) := log (volume x)/3
noncomputable def gap (x y : Shape) := score (add x y) - max (score x) (score y)
noncomputable def rate (x : Shape) := exp (score x / (7/3))
noncomputable def excess (x y : Shape) := score (add x y) - (7/3)*log (rate x + rate y)
abbrev PairOf (x y p q : Shape) := (x=p ∧ y=q) ∨ (x=q ∧ y=p)

-- Integer hundredths for enclosing seventh roots, checked by raising to the seventh power.
def tick (x : Shape) : ℕ :=
  match volume x with
  | 1 => 100
  | 8 => 134
  | 16 => 148
  | 32 => 164
  | 64 => 181
  | 128 => 200
  | 192 => 211
  | 256 => 220
  | 288 => 224
  | 432 => 237
  | 512 => 243
  | 576 => 247
  | 768 => 258
  | 1024 => 269
  | _ => 0

def paired (x y p q : Shape) : Bool :=
  (decide (x = p) && decide (y = q)) || (decide (x = q) && decide (y = p))

def audit (x y : Shape) : Bool :=
  let n := volume (add x y)
  let m := max (volume x) (volume y)
  decide (0 < n) &&
    ((paired x y P Z && decide (n = 180*m)) ||
      (!paired x y P Z && decide (n ≤ 162*m))) &&
    ((paired x y P Q && decide (5*(tick x+tick y+2)^7 < 3*100^7*n)) ||
      (!paired x y P Q && decide (3*100^7*n < 5*(tick x+tick y)^7)))

def scan : Bool :=
  catalogue.all fun x => catalogue.all fun y => audit x y

noncomputable def geometric (x : Shape) :=
  let (a,b,c,d,u,v) := x
  let h : ℝ := √(1+(4/3:ℝ)^2)
  (1+4/3-h)/2*(log a + log b + log c + log d) + (h-4/3)*log u + (h-1)*log v

end Proof.Binary.Duel
