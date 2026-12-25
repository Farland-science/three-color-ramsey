module

public import ProfileBase
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! Shared conventions. All logarithms are natural. A diagonal entry of
a coloring is ignored, even when row and column sets overlap. -/
open Finset Real Profile
noncomputable section
namespace Page
open scoped Classical

abbrev Col := Fin 3
abbrev Orders := Col → ℕ
abbrev Rates := Col → ℝ

def entropy (p z : ℝ) : ℝ :=
  (p+(1-p)*z)*Real.log (1-z+z/p)+(1-p)*(1-z)*Real.log (1-z)

variable {V : Type}

def Mono (χ : V → V → Col) (c : Col) (X : Finset V) : Prop :=
  ∀ v ∈ X, ∀ w ∈ X, v ≠ w → χ v w = c

def Avoid (χ : V → V → Col) (c : Col) (k : ℕ) (X : Finset V) : Prop :=
  ∀ B ⊆ X, Mono χ c B → B.card < k

def Avoids (χ : V → V → Col) (k : Orders) (X : Finset V) : Prop :=
  ∀ c, Avoid χ c (k c) X

def IsEdge (χ : V → V → Col) (c : Col) (v w : V) : Prop :=
  v ≠ w ∧ χ v w = c

def bit (χ : V → V → Col) (c : Col) (v w : V) : ℝ :=
  if IsEdge χ c v w then 1 else 0

def near (χ : V → V → Col) (c : Col) (v : V) (X : Finset V) : Finset V :=
  X.filter (IsEdge χ c v)

def Dense (χ : V → V → Col) (c : Col) (p : ℝ) (X Y : Finset V) : Prop :=
  ∀ v ∈ X, p * (Y.card:ℝ) ≤ (near χ c v Y).card

def size (X : Finset V) := Real.log X.card

def charge (a : Rates) (k : Orders) : ℝ := ∑ c, a c * k c

def Plane (a : Rates) : Prop :=
  ∃ K : ℝ, ∀ (V : Type) [Fintype V] [DecidableEq V]
    (χ : V → V → Col) (X : Finset V) (k : Orders),
    (∀ x y, χ x y = χ y x) → X.Nonempty → Avoids χ k X →
    size X ≤ charge a k + K

end Page

-- Generate shared equations once in the defining module.
section
attribute [local simp] Page.entropy Page.IsEdge Page.near Page.size Page.charge Page.Mono
end
