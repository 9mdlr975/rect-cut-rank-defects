import RectCutRank.Proof.Ranks

namespace Proof.Uniform

open Real Set
open Proof.Aspect (Shape Fits Bounds)

noncomputable def t := √(2:ℝ)-1
noncomputable def s := (1-t)/2
noncomputable def radius (d : ℕ) := ((d:ℝ)^2+1)/(2*d)
def A (x : Shape) := x.1*x.2.1*x.2.2.1*x.2.2.2.1
def B (x : Shape) := x.2.2.2.2.1*x.2.2.2.2.2
def S (x : Shape) := x.1+x.2.1+x.2.2.1+x.2.2.2.1
def U (x : Shape) := x.2.2.2.2.1+x.2.2.2.2.2

noncomputable def price (x : Shape) := s*log (A x)+t*log (B x)
noncomputable def rate (x : Shape) := exp (price x/2)
noncomputable def bill (d : ℕ) (x : Shape) := s*S x + t*U x/radius d

def P (d : ℕ) : Shape := (d,d,d,d,1,d*d)
def Q (d : ℕ) : Shape := (d,d,d,d,d*d,1)

-- The supporting inequality uses two rational endpoints for the rate.
def num (d : ℕ) (x : Shape) := 29*(70*(d^2+1)*S x + 198*d*U x)
def den (d : ℕ) := 2*99*70*(d^2+1)

def test (d : ℕ) (x : Shape) :=
  decide (num d x ^ 116 < den d ^ 116 * A x ^ 17 * B x ^ 24) &&
  decide (num d x ^ 164 < den d ^ 164 * A x ^ 24 * B x ^ 34)

def boundary (d a b c e : ℕ) : Bool :=
  let u := min (a*b) (c*e)
  let v := min (b*c) (e*a)
  if 2 ≤ u ∧ 2 ≤ v then
    test d (a,b,c,e,2,2) && test d (a,b,c,e,u,2) &&
    test d (a,b,c,e,2,v) && test d (a,b,c,e,u,v)
  else true

def grid (d : ℕ) : Bool :=
  let axes := List.range d
  axes.all fun a => axes.all fun b => axes.all fun c => axes.all fun e =>
    boundary d (a+1) (b+1) (c+1) (e+1)

def edges (d : ℕ) : Bool :=
  (List.range d).all fun a => (List.range d).all fun c =>
    let i := a+1
    let j := c+1
    decide (i=d ∧ j=d) || test d (i,i,j,j,1,i*j)
def pack {m : ℕ} (X : Fin m → Shape) : Shape :=
  (∑ i, (X i).1, ∑ i, (X i).2.1, ∑ i, (X i).2.2.1, ∑ i, (X i).2.2.2.1,
    ∑ i, (X i).2.2.2.2.1, ∑ i, (X i).2.2.2.2.2)

noncomputable def total {m : ℕ} (X : Fin m → Shape) := ∑ j, rate (X j)
noncomputable def spectral {m : ℕ} (X : Fin m → Shape) := price (pack X)-2*log (total X)
noncomputable def excess {m : ℕ} [NeZero m] (X : Fin m → Shape) :=
  price (pack X) - (Finset.univ.sup' Finset.univ_nonempty (fun j => price (X j))) - 2*log m

def copies (d : ℕ) {m : ℕ} (X : Fin m → Shape) :=
  (Finset.univ.filter fun j => X j = P d).card

def Balanced (d : ℕ) {m : ℕ} (X : Fin m → Shape) : Prop :=
  (∀ j, X j=P d ∨ X j=Q d) ∧ 2*copies d X = m

noncomputable def cap (d : ℕ) := 2*t*log (radius d)

def side₀ (d : ℕ) : Shape := (d,d,1,1,1,d)
def side₁ (d : ℕ) : Shape := (1,1,d,d,1,d)
def wires (d n : ℕ) : Fin (n+n+2) → Shape :=
  Fin.append (Fin.append (fun _ : Fin n => P d) (fun _ : Fin n => Q d)) ![side₀ d,side₁ d]

noncomputable def gain (z n : ℝ) :=
  let d := z^2
  let w := 2*n*d
  let h := w+2*z
  2*(1-t)*log ((w+(d+1))/h)+t*(log ((w+4*d/(d^2+1))/h)+log ((w+4*d^2/(d^2+1))/h))

end Proof.Uniform
