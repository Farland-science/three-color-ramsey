module

public import PageTests

@[expose] public section

/-! Schur closure and the two polynomial envelopes for the Ramsey comparison. -/

open Finset
noncomputable section
namespace Page

section Gram
variable {I V : Type} [Fintype V]

/-- Nonnegativity of the quadratic form, including for signed weights. -/
private def schurForm (K : V → V → ℝ) : Prop :=
  ∀ w : V → ℝ, 0 ≤ ∑ v, ∑ i, w v * w i * K v i

/-- A single Gram coordinate preserves nonnegative forms by entrywise
multiplication. Each column just rescales the vector of weights. -/
private theorem schurCoord (a : V → ℝ) (g : V → V → ℝ) (ha : ∀ y, 0 ≤ a y)
    (K : V → V → ℝ) (hK : schurForm K) :
    schurForm (fun v i => K v i * ∑ y, a y * g v y * g i y) := by
  intro w
  calc
    0 ≤ ∑ y, a y * ∑ v, ∑ i, (w v * g v y) * (w i * g i y) * K v i :=
      sum_nonneg fun y _ => mul_nonneg (ha y) (hK (fun v => w v * g v y))
    _ = ∑ v, ∑ i, w v * w i * (K v i * ∑ y, a y * g v y * g i y) := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun v _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun i _ => sum_congr rfl fun y _ => ?_
      ring

/-- Strengthening the induction hypothesis to an arbitrary starting kernel
lets the multiplication case compose two applications of the hypothesis. -/
private theorem schurPreserves (a : I → V → ℝ) (g : I → V → V → ℝ)
    (ha : ∀ j y, 0 ≤ a j y) {f : (I → ℝ) → ℝ} (hf : Positive I f) :
    ∀ K : V → V → ℝ, schurForm K →
      schurForm (fun v i => K v i * f (fun j => ∑ y, a j y * g j v y * g j i y)) := by
  induction hf with
  | const c hc =>
    intro K hK w
    simpa only [← mul_assoc, ← sum_mul] using mul_nonneg (hK w) hc
  | coord j => exact schurCoord (a j) (g j) (ha j)
  | add _ _ ihf ihg =>
    intro K hK w
    simpa only [mul_add, sum_add_distrib] using add_nonneg (ihf K hK w) (ihg K hK w)
  | mul _ _ ihf ihg =>
    intro K hK
    simp only [← mul_assoc]
    exact ihg _ (ihf K hK)

theorem gram : GramClaim := by
  intro I V _ C Q hQ w a g ha
  have hOne : schurForm (fun _ _ : V => 1) := by
    intro z
    simpa only [sq, sum_mul_sum, mul_one] using sq_nonneg (∑ i, z i)
  have h := schurPreserves a g ha hQ _ hOne w
  simp only [one_mul, mul_sub, sum_sub_distrib, ← sum_mul, ← sum_mul_sum] at h
  rw [sq, mul_comm C]
  exact sub_nonneg.mp h

end Gram

end Page
