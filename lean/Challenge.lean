module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-!
# A uniform logarithmic bound for three-colour Ramsey numbers

The three target orders need not have comparable sizes. One absolute constant
works for all positive triples. On the diagonal this puts the upper limit
of the k-th roots strictly below 18.75. No existence of an ordinary limit
or effective starting value of k is assumed. All decimals are exact, and
the logarithm is natural.

To read the definitions, identify the vertices with the first N natural
numbers and the colours with 0, 1 and 2. Each edge has exactly one colour.
Symmetry makes edges undirected. The arbitrary diagonal of the colouring
does not affect the condition on a clique.
-/

open Filter
noncomputable section
namespace ThreeColourRamsey

/-- Every three-colouring of the complete graph on N vertices has a clique
of size a in colour 0, of size b in colour 1, or of size c in colour 2. -/
def Wins (a b c N : ℕ) : Prop :=
  ∀ χ : Fin N → Fin N → Fin 3, (∀ v w, χ v w = χ w v) →
    ∃ (i : Fin 3) (S : Finset (Fin N)), S.card = ![a, b, c] i ∧
      ∀ v ∈ S, ∀ w ∈ S, v ≠ w → χ v w = i

/-- The least winning order R(a,b,c). The first assertion of the uniform
theorem proves that this infimum is itself a winning order. -/
def R (a b c : ℕ) : ℕ := sInf {N : ℕ | Wins a b c N}

/-- Theorem 1.1. For each triple the winning order exists. The additive
constant in the log bound is independent of all three target orders. -/
theorem uniform :
    (∀ a b c : ℕ, Wins a b c (R a b c)) ∧
    ∃ C : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
      0 < R a b c ∧ Real.log (R a b c) ≤ 0.97706 * ((a : ℝ) + b + c) + C := by
  sorry

/-- For every sufficiently large k the three-colour diagonal Ramsey
number is strictly less than each of the two displayed powers. -/
theorem eventual :
    ∀ᶠ k : ℕ in atTop,
      (R k k k : ℝ) < (18.749742144 : ℝ) ^ k ∧
      (R k k k : ℝ) < (18.75 : ℝ) ^ k := by
  sorry

/-- The upper limit of the k-th roots is at most exp(2.93118). This
is the form of the bound for the three-colour diagonal growth constant. -/
theorem root :
    limsup (fun k : ℕ => (R k k k : ℝ) ^ ((k : ℝ)⁻¹)) atTop ≤ Real.exp 2.93118 ∧
    Real.exp 2.93118 < 18.749742144 ∧ (18.749742144 : ℝ) < 18.75 := by
  sorry

end ThreeColourRamsey
