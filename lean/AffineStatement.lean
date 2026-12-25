module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-! Independent statements about complete three-color graphs. The
values on the diagonal are immaterial and every edge has exactly one color. -/
open Filter Finset
noncomputable section
namespace Page.Affine

/-- Uniform in all three target orders, with no constraint on their ratios. -/
def AffineClaim : Prop :=
  ∃ C : ℝ, ∀ k : Fin 3 → ℕ, ∀ N : ℕ, 0 < N →
    (0.97706:ℝ) * (∑ i, (k i:ℝ)) + C < Real.log N →
      ∀ χ : Fin N → Fin N → Fin 3, (∀ v w, χ v w = χ w v) →
        ∃ (c : Fin 3) (S : Finset (Fin N)), S.card = k c ∧
          ∀ v ∈ S, ∀ w ∈ S, v ≠ w → χ v w = c

/-- The five displayed linear forms use integer numerators in units of 10⁻¹⁴. -/
def pricesOfOrders : Fin 5 → Fin 3 → ℕ :=
  ![![97706000000000, 97706000000000, 97706000000000],
    ![36920291890559, 164605699655995, 164605699655995],
    ![62603596588815, 128820211455995, 128820211455995],
    ![69428287990841, 69428287990841, 216250000000000],
    ![78482829969407, 78482829969407, 165000000000000]]

/-- One additive constant works for the five forms and all permutations.
Consequently the minimum over all these prices is also valid. -/
def FivePlaneClaim : Prop :=
  ∃ C : ℝ, ∀ i : Fin 5, ∀ σ : Equiv.Perm (Fin 3), ∀ k : Fin 3 → ℕ,
    ∀ N : ℕ, 0 < N →
      (∑ c, ((pricesOfOrders i (σ c):ℝ)/10^14) * k c) + C < Real.log N →
        ∀ χ : Fin N → Fin N → Fin 3, (∀ v w, χ v w = χ w v) →
          ∃ (c : Fin 3) (S : Finset (Fin N)), S.card = k c ∧
            ∀ v ∈ S, ∀ w ∈ S, v ≠ w → χ v w = c

/-- The winning order for three possibly different clique sizes. -/
def TripleAt (a b c N : ℕ) : Prop :=
  ∀ χ : Fin N → Fin N → Fin 3, (∀ v w, χ v w = χ w v) →
    ∃ (i : Fin 3) (S : Finset (Fin N)), S.card = ![a,b,c] i ∧
      ∀ v ∈ S, ∀ w ∈ S, v ≠ w → χ v w = i

def Rabc (a b c : ℕ) := sInf {N : ℕ | TripleAt a b c N}

/-- The infimum is attained. For all positive orders the same additive
constant gives the announced logarithmic upper bound. -/
def TripleOrderClaim : Prop :=
  (∀ a b c : ℕ, TripleAt a b c (Rabc a b c)) ∧
    ∃ C : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
      0 < Rabc a b c ∧ Real.log (Rabc a b c) ≤ 0.97706 * ((a:ℝ)+b+c) + C

def RamseyAt (k N : ℕ) : Prop :=
  ∀ χ : Fin N → Fin N → Fin 3, (∀ v w, χ v w = χ w v) →
    ∃ (c : Fin 3) (S : Finset (Fin N)), S.card = k ∧
      ∀ v ∈ S, ∀ w ∈ S, v ≠ w → χ v w = c

def R₃ (k : ℕ) := sInf {N : ℕ | RamseyAt k N}

/-- Uniform bound on the order of avoiding graphs, with one absolute
additive constant in the natural logarithm. -/
def RateClaim : Prop :=
  ∃ C : ℝ, ∀ k N : ℕ, 0 < N →
    (2.93118:ℝ)*k + C < Real.log N → RamseyAt k N

/-- A bound for the logarithm of the least winning order itself.
The same constant works for every positive target. -/
def OrderClaim : Prop :=
  ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → k ≤ R₃ k ∧
    Real.log (R₃ k) ≤ (2.93118:ℝ)*k + C

/-- The infimum is attained for every k. This excludes an empty set in
the definition of the Ramsey number. -/
def RamseyClaim : Prop :=
  (∀ k : ℕ, RamseyAt k (R₃ k)) ∧
    ∀ᶠ k : ℕ in atTop, (R₃ k:ℝ) < (18.749742144:ℝ)^k ∧ (R₃ k:ℝ) < (18.75:ℝ)^k

def RootClaim : Prop :=
  limsup (fun k : ℕ => (R₃ k:ℝ)^((k:ℝ)⁻¹)) atTop ≤ Real.exp (2.93118) ∧
    Real.exp (2.93118) < 18.749742144 ∧ (18.749742144:ℝ) < 18.75

end Page.Affine
