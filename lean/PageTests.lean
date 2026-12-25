module

public import PageCore

@[expose] public section

/-! Finite data for the simultaneous comparison. The set J indexes
the active columns, with an injective map into the three edge colors. -/
open Finset Real Profile Filter
noncomputable section
namespace Page
open scoped Classical

def tiny : ℝ := 1/(10:ℝ)^14

def allowance : ℝ := 8 * tiny * (2:ℝ)^14

def signTilt (b : Bool) : ℝ := if b then 20/100 else -20/100

def H (J : ℝ) (n : ℕ) : ℝ := 1-J/n

def pin (b : Prop) : ℝ := if b then 1 else 0

variable {I : Type} [Fintype I]

def dot (x y : I → ℝ) := ∑ j, x j * y j

def cost (t p z : I → ℝ) := ∑ j, t j * entropy (p j) (z j)

def bill (a b : Rates) (t p : I → ℝ) (z : Col → I → ℝ) :=
  ∑ c, b c * Real.exp (-a c + cost t p (z c))

inductive Positive (I : Type) : ((I → ℝ) → ℝ) → Prop where
  | const (a : ℝ) (ha : 0 ≤ a) : Positive I (fun _ => a)
  | coord (j : I) : Positive I (fun x => x j)
  | add {f g} : Positive I f → Positive I g → Positive I (fun x => f x + g x)
  | mul {f g} : Positive I f → Positive I g → Positive I (fun x => f x * g x)

structure Test (I : Type) where
  col : I → Col
  t : I → ℝ
  p : I → ℝ
  A : I → ℝ
  a : Rates
  b : Rates
  z : Col → I → ℝ
  e : Fin 6 → ℝ
  w : Fin 6 → I → ℝ
  C : ℝ
  Q : (I → ℝ) → ℝ

structure Envelope (T : Test I) : Prop where
  ip : 0 < T.C
  bpos : ∀ c, 0 < T.b c
  zpos : ∀ c j, -(247/1000) ≤ T.z c j
  enn : ∀ a, 0 ≤ T.e a
  wlo : ∀ a j, -(247/1000) ≤ T.w a j
  whi : ∀ a j, T.w a j ≤ 1
  zle : ∀ c j, T.z c j ≤ 1
  gram : Positive I (fun x => T.Q x - T.C)
  cube : ∀ x : I → ℝ, (∀ j, |x j| ≤ 500) →
    ∀ c, T.Q x ≤ T.b c * Real.exp (dot (T.z c) x) +
      (∑ a, T.e a * Real.exp (dot (T.w a) x)) + tiny * Real.exp (-(20/100)*∑ j, x j)
  growth : ∀ M : ℝ, 500 ≤ M → ∀ x : I → ℝ, (∀ j, |x j| ≤ M) → T.Q x ≤ M^18/(10:ℝ)^25

structure Approved (T : Test I) : Prop extends Envelope T where
  inj : Function.Injective T.col
  tpos : ∀ j, 0 < T.t j
  total : ∑ j, T.t j < 14
  pmin : ∀ j, 20/100 < T.p j
  pmax : ∀ j, T.p j < 1
  apos : ∀ c, 0 < T.a c
  matchPrice : ∀ j, T.a (T.col j) = T.t j * T.A j
  matchTilt : ∀ j, T.z (T.col j) j = 1
  price : bill T.a T.b T.t T.p T.z +
    (∑ a, T.e a * Real.exp (cost T.t T.p (T.w a))) + allowance < T.C

def tent (n : ℕ) (z r x : I → ℝ) :=
  ∏ j, (max 0 (1+z j*r j*x j/n))^n

def EnvelopeClaim : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (T : Test I),
    Fintype.card I ≤ 3 → Envelope T →
    ∀ δ : ℝ, 0 < δ → ∃ τ : ℝ, 0 < τ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ r x : I → ℝ, (∀ j, |r j - 1| ≤ τ) →
      ∀ c, T.Q x ≤ Real.exp δ *
        (T.b c * tent n (T.z c) r x +
          (∑ a, T.e a * tent n (T.w a) r x) +
          tiny * ∑ b : I → Bool, tent n (fun j => signTilt (b j)) r x)

def GramClaim : Prop :=
  ∀ {I V : Type} [Fintype V] (C : ℝ) (Q : (I → ℝ) → ℝ),
    Positive I (fun x => Q x - C) →
    ∀ (w : V → ℝ) (a : I → V → ℝ) (g : I → V → V → ℝ),
      (∀ j y, 0 ≤ a j y) →
      C * (∑ i, w i)^2 ≤ ∑ v, ∑ i, w v * w i *
        Q (fun j => ∑ y, a j y * g j v y * g j i y)

end Page

-- Generate shared equations once in the defining module.
section
attribute [local simp] Page.H Page.signTilt Page.dot Page.tiny Page.allowance Page.cost Page.bill
end

-- All consumers share the same generated equation names.
section
attribute [local simp] Page.tent Page.bit Page.Dense Page.Avoid
end
