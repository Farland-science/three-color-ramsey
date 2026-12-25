module

public import PageTerms

@[expose] public section
open Finset Real Profile Filter
noncomputable section
namespace Page
def CoverClaim : Prop :=
  ∀ (K : Set Rates), IsCompact K →
    ∀ R : Rates → ℝ → ℝ → Prop,
    (∀ p ∈ K, ∃ r : ℝ, 0 < r ∧ ∃ E : ℝ, R p r E) →
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ B : ℝ, ∀ (V : Type) [Fintype V] [DecidableEq V]
      (Y : Finset V) (f : V → Rates) (M : ℝ), Y.Nonempty →
      (∀ v ∈ Y, ∃ p ∈ K, ∀ c, |f v c - p c| < ρ) →
      (∀ p ∈ K, ∀ r E : ℝ, R p r E → ∀ X ⊆ Y, X.Nonempty →
        (∀ v ∈ X, ∀ c, p c - r ≤ f v c) → size X ≤ M + E) →
      size Y ≤ M + B

end Page
