module

public import PageAim

public import Mathlib.Data.Fin.VecNotation

@[expose] public section

open Finset Real Profile
noncomputable section
namespace Page
open scoped Classical

def OfferClaim : Prop :=
  ∀ p A t a b y z : ℝ, 1/20 < p → p < 1 → 0 < A → 0 < t → 0 < a → 0 < b →
    0 < y → y < 1 → 0 < z → z < 1 →
    -Real.log (1-y)+y*(1-z)/z < t*(A+Real.log p) →
    Real.exp (-a)+Real.exp (-b) ≤ Real.exp (Real.log y+(1-y)*(1-z)-t*entropy p z) →
    OneColumn p A t a b

namespace Twin

def paired (P : Polynomial) (u v t t' x x' a : ℝ) : Test (Fin 2) where
  col := Fin.castSucc
  t := ![t,t']
  p := ![u,v]
  A := ![x,x']
  a := ![t*x,t'*x',a]
  b := ![1,1,P.g]
  z := ![![1,P.tilt],![P.tilt,1],![P.beta,P.beta]]
  e := fun _ => 0
  w := fun _ _ => 0
  C := P.C
  Q := fun z => P.Q (z 0) (z 1)

def charge (P : Polynomial) (u v t t' x x' a : ℝ) : ℝ :=
  Real.exp (-t*(x+Real.log u)+t'*entropy v P.tilt) +
  Real.exp (-t'*(x'+Real.log v)+t*entropy u P.tilt) +
  P.g * Real.exp (-a+t*entropy u P.beta+t'*entropy v P.beta)

def TwinClaim : Prop :=
  ∀ (P : Polynomial), Shape P → ∀ (u v t t' x x' a : ℝ),
    0.27 < u → u < 1 → 0.27 < v → v < 1 →
    0 < t → 0 < t' → t+t' < 8 → 0 < x → 0 < x' → 0 < a →
    charge P u v t t' x x' a + 4*2^8/10^11 < P.C →
    Estimate (paired P u v t t' x x' a)

end Twin
end Page
