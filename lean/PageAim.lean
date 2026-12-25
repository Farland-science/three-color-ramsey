module

public import AffineGrades
public import PageTwin

@[expose] public section

/-! A common comparison with a configurable signed buffer, including
one active column with no buffer or restriction on the column weight. -/
open Finset Real Profile Filter
noncomputable section
namespace Page
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

structure Allowed (T : Test I) (χ : V → V → Col) (L : I → ℝ)
    (k : Orders) (X : Finset V) (Y : I → Finset V) : Prop where
  Xne : X.Nonempty
  Yne : ∀ j, (Y j).Nonempty
  rows : Avoids χ k X
  together : ∀ j, Avoid χ (T.col j) (k (T.col j)) (X ∪ Y j)
  bound : ∀ j, ∀ m : ℕ, m ≤ k (T.col j) → ∀ Z ⊆ Y j, Z.Nonempty →
    Avoid χ (T.col j) m Z → size Z ≤ T.A j * m + L j

def Estimate (T : Test I) : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∃ K : ℝ, ∀ (V : Type) [Fintype V] [DecidableEq V]
    (χ : V → V → Col) (L : I → ℝ) (k : Orders) (X : Finset V) (Y : I → Finset V),
    (∀ v w, χ v w = χ w v) → Allowed T χ L k X Y →
    (∀ j, Dense χ (T.col j) (T.p j - ρ) X (Y j)) →
    size X + ∑ j, T.t j * size (Y j) ≤ charge T.a k + dot T.t L + K

def signed (a : ℝ) (b : Bool) : ℝ := if b then a else -a

def Powers (T : Test I) (buf amp : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ τ : ℝ, 0 < τ ∧ ∀ᶠ n : ℕ in atTop,
    ∀ r x : I → ℝ, (∀ j, |r j - 1| ≤ τ) →
    ∀ c, T.Q x ≤ Real.exp δ *
      (T.b c * tent n (T.z c) r x +
        (∑ a, T.e a * tent n (T.w a) r x) +
        buf * ∑ b : I → Bool, tent n (fun j => signed amp (b j)) r x)

def Guard (p z : ℝ) := 0 ≤ z ∨ (24/100 < p ∧ -(300/1000) ≤ z)

structure Permit (T : Test I) (buf amp cap : ℝ) : Prop where
  inj : Function.Injective T.col
  ip : 0 < T.C
  bpos : ∀ c, 0 < T.b c
  enn : ∀ a, 0 ≤ T.e a
  zguard : ∀ c j, Guard (T.p j) (T.z c j)
  wguard : ∀ a j, Guard (T.p j) (T.w a j)
  zle : ∀ c j, T.z c j ≤ 1
  whi : ∀ a j, T.w a j ≤ 1
  gram : Positive I (fun x => T.Q x - T.C)
  tpos : ∀ j, 0 < T.t j
  total : ∑ j, T.t j < cap
  pmin : ∀ j, 1/20 < T.p j
  pmax : ∀ j, T.p j < 1
  apos : ∀ c, 0 < T.a c
  matchPrice : ∀ j, T.a (T.col j) = T.t j * T.A j
  matchTilt : ∀ j, T.z (T.col j) j = 1
  buffer : 0 ≤ buf
  amplitude : 0 ≤ amp
  span : ∀ j, amp < T.p j
  norm : amp < 1
  approximation : Powers T buf amp
  price : bill T.a T.b T.t T.p T.z +
    (∑ a, T.e a * Real.exp (cost T.t T.p (T.w a))) +
    buf * (2:ℝ)^(Fintype.card I) * Real.exp (cap * Real.log 2) < T.C

def Common : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (T : Test I) (buf amp cap : ℝ),
    Permit T buf amp cap → Estimate T

def Standard : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (T : Test I), AffineApproved T → Estimate T

def GeneralTiltClaim : Prop :=
  ∀ (J p z K δ : ℝ), 0 < J → 1/20 < p → p < 1 → 0 < δ →
    ((Guard p z ∧ z ≤ 1 ∧ K = entropy p z) ∨
      (|z| < p ∧ K = Real.log 2)) →
    ∃ τ : ℝ, 0 < τ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (d D : ℝ), p ≤ d → d ≤ 1 → 0 ≤ D → D ≤ 1 → n * |D-d| ≤ τ →
      let h := H J n
      (D*(1-z+z/d)^(1/h) + (1-D)*(1-z)^(1/h))^(h*n) ≤ Real.exp (J*K+δ)

def OneColumn (p A t a b : ℝ) : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∃ K : ℝ,
    ∀ (V : Type) [Fintype V] [DecidableEq V] (χ : V → V → Col)
      (X Y : Finset V) (i j k : ℕ) (L : ℝ),
      (∀ v w, χ v w = χ w v) → X.Nonempty → Y.Nonempty →
      Avoid χ 0 i (X ∪ Y) → Avoid χ 1 j X → Avoid χ 2 k X →
      (∀ m : ℕ, m ≤ i → ∀ Z ⊆ Y, Z.Nonempty → Avoid χ 0 m Z → size Z ≤ A*m+L) →
      Dense χ 0 (p-ρ) X Y →
      size X+t*size Y ≤ t*(A*i+L) + a*j+b*k+K

def OneClaim : Prop :=
  ∀ p A t a a' z b L C : ℝ, 1/20 < p → p < 1 → 0 < A → 0 < t → 0 < a → 0 < a' →
    0 < z → z ≤ 1 → 0 < b → 0 < L → 0 < C →
    C ≤ L*(1-Real.log L) →
    C ≤ L/z*(1-Real.log (L/(b*z))) →
    Real.exp (-t*(A+Real.log p)) +
      b*(Real.exp (-a)+Real.exp (-a'))*Real.exp (t*entropy p z) < C →
    OneColumn p A t a a'

end Page

-- All consumers share the same generated equation names.
section
attribute [local simp] Page.signed
end
