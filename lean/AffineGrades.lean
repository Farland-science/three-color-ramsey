module

public import PageColumn

@[expose] public section
open Finset Real Profile Filter
noncomputable section
namespace Page
open scoped Classical

def AffineEntropyClaim : Prop :=
  ∀ z : ℝ, -(300/1000) ≤ z → z ≤ 1 →
    AntitoneOn (fun p => entropy p z) (Set.Ioi (24/100)) ∧
    ConvexOn ℝ (Set.Ioi (24/100)) (fun p => entropy p z)

variable {I : Type} [Fintype I]

structure AffineEnvelope (T : Test I) : Prop where
  ip : 0 < T.C
  bpos : ∀ c, 0 < T.b c
  zpos : ∀ c j, -(300/1000) ≤ T.z c j
  enn : ∀ a, 0 ≤ T.e a
  wlo : ∀ a j, -(300/1000) ≤ T.w a j
  whi : ∀ a j, T.w a j ≤ 1
  zle : ∀ c j, T.z c j ≤ 1
  gram : Positive I (fun x => T.Q x - T.C)
  cube : ∀ x : I → ℝ, (∀ j, |x j| ≤ 500) →
    ∀ c, T.Q x ≤ T.b c * Real.exp (dot (T.z c) x) +
      (∑ a, T.e a * Real.exp (dot (T.w a) x)) + tiny * Real.exp (-(20/100)*∑ j, x j)
  growth : ∀ M : ℝ, 500 ≤ M → ∀ x : I → ℝ, (∀ j, |x j| ≤ M) → T.Q x ≤ 4*M^9

structure AffineApproved (T : Test I) : Prop extends AffineEnvelope T where
  inj : Function.Injective T.col
  tpos : ∀ j, 0 < T.t j
  total : ∑ j, T.t j < 14
  pmin : ∀ j, 24/100 < T.p j
  pmax : ∀ j, T.p j < 1
  apos : ∀ c, 0 < T.a c
  matchPrice : ∀ j, T.a (T.col j) = T.t j * T.A j
  matchTilt : ∀ j, T.z (T.col j) j = 1
  price : bill T.a T.b T.t T.p T.z +
    (∑ a, T.e a * Real.exp (cost T.t T.p (T.w a))) + allowance < T.C

def AffineEnvelopeClaim : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (T : Test I),
    Fintype.card I ≤ 3 → AffineEnvelope T →
    ∀ δ : ℝ, 0 < δ → ∃ τ : ℝ, 0 < τ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ r x : I → ℝ, (∀ j, |r j - 1| ≤ τ) →
      ∀ c, T.Q x ≤ Real.exp δ *
        (T.b c * tent n (T.z c) r x +
          (∑ a, T.e a * tent n (T.w a) r x) +
          tiny * ∑ b : I → Bool, tent n (fun j => signTilt (b j)) r x)

end Page
