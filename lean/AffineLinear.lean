module

public import AffineGrid
public import TwinData

@[expose] public section
open Real Finset Page.Checked Page.Cells
namespace Page.Affine

def money (n : ℕ) := Fr.frac n (10^42)
def amount (n : ℕ) := Fr.frac n (10^28)
def pct (n : ℕ) := Fr.frac n (10^14)
def fraction (n : ℕ) := scalar n

def inversePair (a b : ℤ) (c : Fr) :=
  smaller (under a+under b) (c*under a*under b)
def limits (s : Data) (i : ℕ) (p : ℕ) :=
  inversePair ((s i 1:ℤ)*10^6) ((s i 2:ℤ)*10^6) (one-fraction p)
def emptyTest (s : Data) (i p : ℕ) :=
  limits s i p && expUpper (-(s i 0:ℤ)*10^6) (fraction p)

structure Linear where
  r : Raw 1
  p : ℕ
  y : ℕ
  z : ℕ
  lp : ℤ
  lm : ℤ
  ly : ℤ
  div : DivInfo
  e1 : ℤ
  e2 : ℤ
  f : ℤ
def linearTest (s : Data) (n i : ℕ) (l : Linear) :=
  let p := fraction l.p
  let y := pct l.y
  let z := pct l.z
  let t := amount (l.r.comb 0).mass
  let a := money (l.r.price 0)
  verifyMix s n i l.r && limits s i l.p &&
  decide (10^20 < 20*l.p) && decide (l.p<10^20) &&
  decide (0 < l.y) && decide (l.y<unit) && decide (0 < l.z) && decide (l.z<unit) &&
  logLower p l.lp && logLower (one-y) l.lm && logLower y l.ly && divTest p z l.div &&
  smaller (-scalar l.lm*z+y*(one-z)) ((a+t*scalar l.lp)*z) &&
  atMost (scalar l.e1) (money (l.r.price 1)) && atMost (scalar l.e2) (money (l.r.price 2)) &&
  atMost (scalar l.f) (scalar l.ly+(one-y)*(one-z)-t*divCeil p z l.div) &&
  inversePair l.e1 l.e2 (under l.f)

def LinearProof (s : Data) (n i : ℕ) :=
  (∃ p, emptyTest s i p = true) ∨ ∃ l, linearTest s n i l = true

def Works (s : Data) (n i : ℕ) :=
  ∀ p, Region (realBook s i) p → Window (realBook s) n (realBook s i) p

def FirstSound : Prop :=
  ∀ s n i, LinearProof s n i → Works s n i

end Page.Affine

section
attribute [local simp] Page.Affine.amount Page.Affine.money Page.Affine.fraction Page.Affine.pct
end
