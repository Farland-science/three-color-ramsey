module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! A finite probability law and its expectation operator. -/
open Finset Real
noncomputable section
namespace Profile

structure Law (ι : Type) [Fintype ι] where
  w : ι → ℝ
  nonneg : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1

namespace Law

variable {ι κ : Type} [Fintype ι] [Fintype κ] (P : Law ι)

def E (f : ι → ℝ) : ℝ := ∑ i, P.w i * f i

theorem mono {f g : ι → ℝ} (h : ∀ i, f i ≤ g i) : P.E f ≤ P.E g :=
  sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (P.nonneg i))

theorem ge_zero {f : ι → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ P.E f :=
  sum_nonneg (fun i _ => mul_nonneg (P.nonneg i) (h i))

@[simp] theorem const (c : ℝ) : P.E (fun _ => c) = c := by
  rw [E, ← sum_mul, P.total, one_mul]

theorem add (f g : ι → ℝ) :
    P.E (fun i => f i + g i) = P.E f + P.E g := by
  simp only [E, mul_add, sum_add_distrib]

theorem sub (f g : ι → ℝ) :
    P.E (fun i => f i - g i) = P.E f - P.E g := by
  simp only [E, mul_sub, sum_sub_distrib]

theorem scale (c : ℝ) (f : ι → ℝ) :
    P.E (fun i => c * f i) = c * P.E f := by
  simp only [E, mul_left_comm c, mul_sum]

theorem rightScale (c : ℝ) (f : ι → ℝ) :
    P.E (fun i => f i * c) = P.E f * c := by
  simp only [E, mul_assoc, sum_mul]

theorem div (c : ℝ) (f : ι → ℝ) :
    P.E (fun i => f i / c) = P.E f / c := by
  simp only [div_eq_mul_inv, P.rightScale]

def joint (Q : Law κ) : Law (ι × κ) where
  w := fun x => P.w x.1 * Q.w x.2
  nonneg := fun x => mul_nonneg (P.nonneg _) (Q.nonneg _)
  total := by simp [Fintype.sum_prod_type, ← mul_sum, Q.total, P.total]

theorem jointE (Q : Law κ) (f : ι × κ → ℝ) :
    (P.joint Q).E f = P.E (fun i => Q.E (fun j => f (i,j))) := by
  simp only [E, joint, Fintype.sum_prod_type, mul_sum, mul_assoc]

end Law
end Profile
