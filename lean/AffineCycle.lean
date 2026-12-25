module

public import AffineCoverDefs

@[expose] public section

open Finset Real
noncomputable section
namespace Page.Affine
open scoped Classical

abbrev Book := ℕ → Rates

def InBook (S : Book) (n : ℕ) (u : Rates) :=
  ∃ i < n, ∃ σ : Equiv.Perm Col, ∀ j, u j = S i (σ j)

def PositiveBook (S : Book) (n : ℕ) := ∀ i < n, ∀ c, 0 < S i c

def swap (i : ℕ) (v : Rates) : Rates :=
  match i % 6 with
  | 0 => ![v 0,v 1,v 2]
  | 1 => ![v 0,v 2,v 1]
  | 2 => ![v 1,v 0,v 2]
  | 3 => ![v 1,v 2,v 0]
  | 4 => ![v 2,v 0,v 1]
  | _ => ![v 2,v 1,v 0]

def readAt (S : Book) (i : ℕ) := swap i (S (i/6))

structure Mix where
  ref : Col → ℕ
  weight : Rates

def Mix.Valid (m : Mix) (n : ℕ) :=
  ∀ i, m.ref i < 6*n ∧ 0 ≤ m.weight i

def Mix.sum (m : Mix) := ∑ i, m.weight i

def Mix.row (m : Mix) (S : Book) (c : Col) :=
  ∑ i, m.weight i * readAt S (m.ref i) c

def Region (u p : Rates) :=
  (∀ c, 0 ≤ p c) ∧ (∑ c, p c) = 1 ∧ ∀ c, p c ≤ Real.exp (-u c)

def Balanced {I : Type} [Fintype I] (S : Book) (n : ℕ) (u : Rates)
    (col : I → Col) (t : I → ℝ) (a : Rates) :=
  ∃ (κ : ℝ) (v : Rates) (mix : I → Mix),
    0 ≤ κ ∧ InBook S n v ∧ (∀ j, (mix j).Valid n) ∧
    (∀ j, (mix j).sum = t j) ∧
    (∀ j, (mix j).row S (col j) ≤ a (col j)) ∧
    ∀ c, a c + κ*v c + (∑ j with col j ≠ c, (mix j).row S c) ≤
      (1+κ+∑ j, t j)*u c

def Tight {V : Type} (S : Book) (n : ℕ) (u : Rates)
    (χ : V → V → Col) (Y : Finset V) (k : Orders) : Prop :=
  ∀ v : Rates, InBook S n v → ∀ m : Orders, (∀ c, m c ≤ k c) →
    ∀ Z ⊆ Y, Z.Nonempty → Avoids χ m Z →
    size Z ≤ charge v m + (size Y - charge u k)

def Window (S : Book) (n : ℕ) (u p : Rates) : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∃ C : ℝ, ∀ (V : Type) [Fintype V] [DecidableEq V]
    (χ : V → V → Col) (X Y : Finset V) (k : Orders),
    (∀ v w, χ v w = χ w v) → X.Nonempty → X ⊆ Y → Avoids χ k Y →
    Tight S n u χ Y k →
    (∀ c, Dense χ c (p c - ρ) X Y) → size X ≤ charge u k+C

def Transfer : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (T : Test I)
    (S : Book) (n : ℕ) (u p : Rates),
    (∀ j, 0 < T.t j) → (∀ j, T.p j ≤ p (T.col j)) →
    (∀ j, T.a (T.col j)=T.t j*T.A j) →
    Balanced S n u T.col T.t T.a → Estimate T → Window S n u p

def Closed : Prop :=
  ∀ (S : Book) (n : ℕ), 0 < n → PositiveBook S n →
    (∀ i < n, ∀ p, Region (S i) p → Window S n (S i) p) →
    ∀ i < n, Plane (S i)

def PermutationClaim : Prop :=
  ∀ (S : Book) (n : ℕ) (u p : Rates) (σ : Equiv.Perm Col),
    (∀ c, u (σ c) = u c) → Window S n u (p ∘ σ) → Window S n u p

end Page.Affine

-- Materialize shared reduction lemmas before importing the independent proofs.
section
attribute [local simp] Page.Affine.Mix.row Page.Affine.Mix.sum
end
