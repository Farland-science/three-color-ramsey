module

public import AffineLinear

@[expose] public section
open Finset Real Page.Cells Page.Checked
namespace Page.Affine
structure PolyData where
  tilt : ℕ
  beta : ℕ
  g : ℕ
  C : ℕ

def constants : Fin 6 → PolyData := ![
  ⟨332300,520600,937940,85817687⟩,
  ⟨352000,547000,949850,87381000⟩,
  ⟨307600,500000,907350,83633194⟩,
  ⟨359600,550000,960700,87870266⟩,
  ⟨321350,533490,908730,85150000⟩,
  ⟨295000,480000,889000,81900000⟩]

def ppm (n : ℕ) := Fr.frac n (10^6)

def cents (n : ℕ) := Fr.frac n (10^8)

structure Evidence where
  lu : ℤ
  lv : ℤ
  tu : DivInfo
  tv : DivInfo
  bu : DivInfo
  bv : DivInfo
  a : ℤ
  b : ℤ
  c : ℤ

def paid (g C : Fr) (a b c : ℤ) :=
  let x := under (-a)
  let y := under (-b)
  let z := under (-c)
  let r := Fr.frac (4*2^8) (10^11)
  smaller (Fr.integer 0) x && smaller (Fr.integer 0) y && smaller (Fr.integer 0) z &&
    smaller (y*z+x*z+g*x*y+r*x*y*z) (C*x*y*z)

def checkFee (S : ℕ) (m : Fin 6) (r : Raw 2) (z : ℕ) (l : Evidence) :=
  let a := fraction z
  let b := fraction S - a
  let w := constants m
  let t := ppm w.tilt
  let h := ppm w.beta
  let j := amount (r.comb 0).mass
  let k := amount (r.comb 1).mass
  logLower a l.lu && logLower b l.lv &&
    divTest a t l.tu && divTest b t l.tv && divTest a h l.bu && divTest b h l.bv &&
    atMost (-money (r.price 0)-j*scalar l.lu+k*divCeil b t l.tv) (scalar l.a) &&
    atMost (-money (r.price 1)-k*scalar l.lv+j*divCeil a t l.tu) (scalar l.b) &&
    atMost (-money (r.price 2)+j*divCeil a h l.bu+k*divCeil b h l.bv) (scalar l.c) &&
    paid (ppm w.g) (cents w.C) l.a l.b l.c

def verify2 (s : Data) (i S H : ℕ) :=
  decide (s i 0 = s i 1) && decide (0<S) && decide (S < 10^20) &&
    decide (S < 2*H) && decide (H<S) &&
    expUpper (-(s i 2:ℤ)*10^6) (one-fraction S) &&
    expUpper (-(s i 0:ℤ)*10^6) (fraction H)

structure Band where
  l : ℕ
  h : ℕ
  m : Fin 6
  r : Raw 2
  left : Evidence
  right : Evidence

def checkBand (s : Data) (n i S : ℕ) (b : Band) :=
  verifyMix s n i b.r && decide (27*10^18 < b.l) && decide (b.l < b.h) &&
    decide (b.h + 27*10^18 < S) &&
    decide ((b.r.comb 0).mass + (b.r.comb 1).mass < 8*10^28) &&
    checkFee S b.m b.r b.l b.left && checkFee S b.m b.r b.h b.right

def PairProof (s : Data) (n i : ℕ) : Prop :=
  ∃ S H : ℕ, verify2 s i S H = true ∧
    ∀ u : ℝ, (fraction S).val / 2 ≤ u → u ≤ (fraction H).val →
      ∃ b, checkBand s n i S b = true ∧ (fraction b.l).val ≤ u ∧ u ≤ (fraction b.h).val

def fee (m : Fin 6) (r : Raw 2) (u v : ℝ) :=
  Twin.charge (Twin.polys m) u v (r.t 0) (r.t 1) (r.a 0/r.t 0)
    (r.a 1/r.t 1) (r.a 2) + 4*2^8/10^11 < (Twin.polys m).C

def FeeSound : Prop :=
  ∀ S m r z l, checkFee S m r z l = true →
    0 < r.t 0 → 0 < r.t 1 →
    0 < (fraction z).val → (fraction z).val ≤ 1 →
    0 < (fraction S).val - (fraction z).val →
      (fraction S).val - (fraction z).val ≤ 1 →
    fee m r (fraction z).val ((fraction S).val-(fraction z).val)

def PairSound : Prop :=
  ∀ s n i, PairProof s n i → Works s n i

end Page.Affine
