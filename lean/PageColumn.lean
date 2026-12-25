module

public import PageTests

@[expose] public section

/-! A variational condition on a probability law over rows and one column.
The row and column sets are embedded in the same finite ambient type. -/
open Finset Real Profile Filter
noncomputable section
namespace Page
open scoped Classical

variable {V : Type} [Fintype V]

def Supported (ν : Law V) (Y : Finset V) := ∀ i ∉ Y, ν.w i = 0

def mass (ν : Law V) (S : Finset V) := ∑ i ∈ S, ν.w i

def norm (ν : Law V) (h : ℝ) := ∑ y, (ν.w y) ^ h

def tweak (ν : Law V) (h : ℝ) (y : V) := norm ν h * (ν.w y)^(1-h)

def tariff (ν : Law V) (h : ℝ) (n : ℕ) (f : V → ℝ) : ℝ :=
  (ν.E (fun y => (f y) ^ (1/h))) ^ (h*n)

def Cut (ν : Law V) (Y : Finset V) (J η : ℝ) :=
  ∀ S ⊆ Y, (mass ν S)^J ≤ ((S.card:ℝ)/Y.card)^η

structure Stationary (μ ν : Law V) (Y : Finset V) (d : V → V → ℝ)
    (h η : ℝ) (n : ℕ) : Prop where
  one : ∀ i, 0 < μ.w i → ∑ y, d i y = 1
  optimal : ∀ f : V → ℝ, (∀ y, 0 ≤ f y) →
    μ.E (fun i => (max 0 (dot (d i) f))^n) ≤ tariff ν h n f
  restrict : ∀ S ⊆ Y, S.Nonempty →
    μ.E (fun i => (max 0 (∑ y ∈ S, d i y))^n) ≤
      ((S.card:ℝ)/Y.card)^η * (mass ν S)^(h*n)

def MomentClaim : Prop :=
  ∀ (J η δ : ℝ), 0 < η → η < J → 0 < δ → ∀ᶠ n : ℕ in atTop,
    ∀ {V : Type} [Fintype V] [DecidableEq V] (ν : Law V) (Y : Finset V),
      Y.Nonempty → Supported ν Y → Cut ν Y J η →
      tariff ν (H J n) n (tweak ν (H J n)) ≤ 1+δ

def DeviationClaim : Prop :=
  ∀ (J η δ τ : ℝ), 0 < η → η < J → 0 < δ → 0 < τ → ∀ᶠ n : ℕ in atTop,
    Even n → ∀ {V : Type} [Fintype V] [DecidableEq V] (μ ν : Law V)
    (Y : Finset V) (d : V → V → ℝ), Y.Nonempty → Supported ν Y →
    Stationary μ ν Y d (H J n) η n →
    μ.E (fun i => pin (τ < n * |dot (d i) (tweak ν (H J n)) - 1|)) ≤ δ

def ShiftClaim : Prop :=
  ∀ δ τ : ℝ, 0 < δ → 0 < τ → ∀ᶠ n : ℕ in atTop,
    ∀ {V : Type} [Fintype V] (μ : Law V) (u : V → ℝ),
    (∀ l : ℝ, 3/4 ≤ l → l ≤ 5/4 →
      μ.E (fun i => (l * max 0 (1+(1-l)*u i))^n) ≤ 1) →
    μ.E (fun i => pin (τ < |u i - 1|)) ≤ δ

def TiltClaim : Prop :=
  ∀ (J p z K δ : ℝ), 0 < J → 20/100 < p → p < 1 → 0 < δ →
    ((-(247/1000) ≤ z ∧ z ≤ 1 ∧ K = entropy p z) ∨
      (|z| = 20/100 ∧ K = Real.log 2)) →
    ∃ τ : ℝ, 0 < τ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (d D : ℝ), p ≤ d → d ≤ 1 → 0 ≤ D → D ≤ 1 → n * |D-d| ≤ τ →
      let h := H J n
      (D*(1-z+z/d)^(1/h) + (1-D)*(1-z)^(1/h))^(h*n) ≤ Real.exp (J*K+δ)

def EntropyClaim : Prop :=
  ∀ z : ℝ, -(247/1000) ≤ z → z ≤ 1 →
    AntitoneOn (fun p => entropy p z) (Set.Ioi (20/100)) ∧
    ConvexOn ℝ (Set.Ioi (20/100)) (fun p => entropy p z)

end Page

-- Generate shared equations once in the defining module.
section
attribute [local simp] Page.tariff Page.mass
end
