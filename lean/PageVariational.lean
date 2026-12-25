module

public import PageColumn

@[expose] public section

/-! Finite graph comparison interfaces. B is the family of column kernels.
The shifts are subtracted before any reweighting. -/
open Finset Real Profile Filter
noncomputable section
namespace Page
open scoped Classical

variable {V I : Type} [Fintype V] [Fintype I]

def kernel (B : I → V → V → ℝ) (δ : I → ℝ) (j : I) (i y : V) :=
  B j i y - δ j

def entry (B : I → V → V → ℝ) (ν : I → Law V) (h : I → ℝ) (i : V) (j : I) :=
  ∑ y, (ν j).w y ^ h j * B j i y

def row (n : ℕ) (B : I → V → V → ℝ) (ν : I → Law V) (h : I → ℝ) (i : V) :=
  ∏ j, (max 0 (entry B ν h i j))^n

def rows (n : ℕ) (B : I → V → V → ℝ) (ν : I → Law V) (h : I → ℝ) (X : Finset V) :=
  ∑ i ∈ X, row n B ν h i

def merit (n : ℕ) (B : I → V → V → ℝ) (ν : I → Law V) (h δ : I → ℝ) (X : Finset V) :=
  (∏ j, δ j)^n * rows n (kernel B δ) ν h X

def Admissible (Y : I → Finset V) (ν : I → Law V) (δ : I → ℝ) :=
  (∀ j, Supported (ν j) (Y j)) ∧ ∀ j, 0 ≤ δ j ∧ δ j ≤ 1

def MaxClaim : Prop :=
  ∀ {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    (n : ℕ) (B : I → V → V → ℝ) (h : I → ℝ) (X : Finset V) (Y : I → Finset V),
    (∀ j, 0 < h j) → (∀ j, (Y j).Nonempty) →
    ∃ (ν : I → Law V) (δ : I → ℝ), Admissible Y ν δ ∧
      ∀ (ν' : I → Law V) (δ' : I → ℝ), Admissible Y ν' δ' →
        merit n B ν' h δ' X ≤ merit n B ν h δ X

def quotient (B : I → V → V → ℝ) (ν : I → Law V) (h : I → ℝ) (i : V) (j : I) (y : V) :=
  ((ν j).w y ^ h j * B j i y) / entry B ν h i j

def response (n : ℕ) (B : I → V → V → ℝ) (ν : I → Law V) (h : I → ℝ)
    (f : I → V → ℝ) (i : V) :=
  ∏ j, (max 0 (dot (quotient B ν h i j) (f j)))^n

def costProduct (n : ℕ) (ν : I → Law V) (h : I → ℝ) (f : I → V → ℝ) :=
  ∏ j, tariff (ν j) (h j) n (f j)

def Distribution (n : ℕ) (B : I → V → V → ℝ) (ν : I → Law V) (h : I → ℝ)
    (X : Finset V) (μ : Law V) :=
  ∀ i, μ.w i = if i ∈ X then row n B ν h i / rows n B ν h X else 0

def TransferClaim : Prop :=
  ∀ {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    (n : ℕ) (B : I → V → V → ℝ) (h : I → ℝ)
    (X Z : Finset V) (Y : I → Finset V) (μ : Law V) (ν : I → Law V)
    (f : I → V → ℝ) (L : ℝ),
    0 < n → (∀ j, 0 < h j) → 0 < rows n B ν h X → Distribution n B ν h X μ →
    (∀ j y, 0 ≤ f j y) → (∀ j y, y ∉ Y j → (ν j).w y = 0 ∨ f j y = 0) →
    (∀ ν' : I → Law V, (∀ j, Supported (ν' j) (Y j)) →
      rows n B ν' h Z ≤ L * rows n B ν h X) →
    (∑ i ∈ Z, μ.w i * response n B ν h f i) ≤ L * costProduct n ν h f

def SchurClaim : Prop := GramClaim

end Page

namespace Page
open Profile Finset

def NormClaim : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (ν : Law V) (Y : Finset V) (h : ℝ),
    Y.Nonempty → Supported ν Y → 0 < h → h ≤ 1 →
      norm ν h ≤ (Y.card:ℝ)^(1-h)

end Page
