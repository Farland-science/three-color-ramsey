module

public import PageVariational
public import PageAim

@[expose] public section

/-! The weighted comparison and its finite graph input. All auxiliary
orders are allowed to vary independently. A column only needs an upper
bound for its own subsets with the corresponding residual order. -/
open Finset Real Profile Filter
noncomputable section
namespace Page
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

structure Config (I : Type) extends Test I where
  buf : ℝ
  amp : ℝ
  cap : ℝ

def Config.certified (T : Config I) := Permit T.toTest T.buf T.amp T.cap

def SmallShift : Prop :=
  ∀ δ τ : ℝ, 0 < δ → 0 < τ → ∀ᶠ n : ℕ in atTop,
    ∀ {V : Type} [Fintype V] (μ : Law V) (u : V → ℝ),
    (∀ l : ℝ, 19/20 ≤ l → l ≤ 21/20 →
      μ.E (fun i => (l * max 0 (1+(1-l)*u i))^n) ≤ 1) →
    μ.E (fun i => pin (τ < |u i - 1|)) ≤ δ

def shiftedP (T : Config I) (d : ℝ) (j : I) := T.p j - d
def shiftedT (T : Config I) (d : ℝ) (j : I) := T.t j + d
def power (T : Config I) (d : ℝ) (n : ℕ) (j : I) := H (shiftedT T d j) n

def testPrice (T : Config I) (d : ℝ) (c : Col) :=
  Real.exp (cost (shiftedT T d) (shiftedP T d) (T.z c) + 3*d)

def auxPrice (T : Config I) (d : ℝ) (a : Fin 6) :=
  Real.exp (cost (shiftedT T d) (shiftedP T d) (T.w a) + 3*d)

def signPrice (T : Config I) (d : ℝ) := Real.exp (T.cap*Real.log 2+3*d)

def price (T : Config I) (d : ℝ) :=
  Real.exp d * ((∑ c, T.b c * ((Real.exp (-T.a c)+d) * testPrice T d c)) +
    (∑ a, T.e a * auxPrice T d a) +
    T.buf * (2:ℝ)^(Fintype.card I) * signPrice T d)

structure Room (T : Config I) (d : ℝ) : Prop where
  approved : Permit T.toTest T.buf T.amp T.cap
  pos : 0 < d
  small : d < 1
  min : ∀ j, 1/20 < shiftedP T d j
  total : ∑ j, shiftedT T d j ≤ T.cap
  zguard : ∀ c j, Guard (shiftedP T d j) (T.z c j)
  wguard : ∀ a j, Guard (shiftedP T d j) (T.w a j)
  span : ∀ j, T.amp < shiftedP T d j
  margin : price T d < T.C * (1-d)^2

def factorTariff (h d D z : ℝ) (n : ℕ) :=
  (D*(1-z+z/d)^(1/h) + (1-D)*(1-z)^(1/h))^(h*n)

structure Fine (T : Config I) (d τ : ℝ) (n : ℕ) : Prop extends Room T d where
  tol : 0 < τ
  npos : 0 < n
  diag : 1/(n:ℝ) ≤ d
  hpos : ∀ j, 0 < power T d n j
  hle : ∀ j, power T d n j ≤ 1
  envelope : ∀ r x : I → ℝ, (∀ j, |r j - 1| ≤ τ) →
      ∀ c, T.Q x ≤ Real.exp d *
        (T.b c * tent n (T.z c) r x +
          (∑ a, T.e a * tent n (T.w a) r x) +
          T.buf * ∑ b : I → Bool, tent n (fun j => signed T.amp (b j)) r x)
  tilt : ∀ (j : I) (z K : ℝ),
    ((∃ c, z = T.z c j ∧ K = entropy (shiftedP T d j) z) ∨
      (∃ a, z = T.w a j ∧ K = entropy (shiftedP T d j) z) ∨
      (∃ b, z = signed T.amp b ∧ K = Real.log 2)) →
    ∀ (p D : ℝ), shiftedP T d j ≤ p → p ≤ 1 → 0 ≤ D → D ≤ 1 → n * |D-p| ≤ τ →
      factorTariff (power T d n j) p D z n ≤ Real.exp (shiftedT T d j*K+d)
  deviation : ∀ (j : I) {V : Type} [Fintype V] [DecidableEq V] (μ ν : Law V)
    (Y : Finset V) (w : V → V → ℝ), Y.Nonempty → Supported ν Y →
    Stationary μ ν Y w (power T d n j) d n →
    μ.E (fun i => pin (τ < n * |dot (w i) (tweak ν (power T d n j)) - 1|)) ≤ d/6
  shift : ∀ {V : Type} [Fintype V] (μ : Law V) (u : V → ℝ),
    (∀ l : ℝ, 19/20 ≤ l → l ≤ 21/20 →
      μ.E (fun i => (l * max 0 (1+(1-l)*u i))^n) ≤ 1) →
    μ.E (fun i => pin (τ < |u i - 1|)) ≤ d/6

structure Inputs : Prop where
  maximum : MaxClaim
  normBound : NormClaim
  transfer : TransferClaim
  grams : GramClaim
  deviation : DeviationClaim
  shift : SmallShift
  tilt : GeneralTiltClaim

end Page
