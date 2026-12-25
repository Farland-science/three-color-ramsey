module

public import PageExp

@[expose] public section

/-! Real comparisons from natural number certificates. Grid inputs are
scaled by 10^16, while expFloor outputs are scaled by 10^40. -/
namespace Page

/-- A lower bound for the exponential at the negated grid point
gives an upper bound at the grid point by reciprocation. -/
theorem exp_upper_grid (x y : ℝ) (a : ℤ) (b : ℕ)
    (ha : x ≤ (a:ℝ)/10^16) (hb : (b:ℝ)/10^16 ≤ y)
    (cert : 10^56 ≤ expFloor (-a) * b) : Real.exp x ≤ y := by
  refine (Real.exp_le_exp.mpr ha).trans (le_trans ?_ hb)
  have h := expFloor_le (-a)
  rw [Int.cast_neg, neg_div] at h
  rw [← inv_inv (Real.exp _), ← Real.exp_neg,
    inv_le_iff_one_le_mul₀ (Real.exp_pos _), mul_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (by positivity))
  have hc := (Nat.cast_le (α := ℝ)).mpr cert
  push_cast at hc
  linarith only [hc]

/-- Bound a positive input by the exponential of a rounded-down exponent. -/
theorem log_upper_grid (x y : ℝ) (a : ℤ) (b : ℕ)
    (hx : 0 < x) (ha : (a:ℝ)/10^16 ≤ y) (hb : x ≤ (b:ℝ)/10^16)
    (cert : b * 10^24 ≤ expFloor a) : Real.log x ≤ y := by
  apply (Real.log_le_iff_le_exp hx).mpr
  refine hb.trans (le_trans ?_ ((expFloor_le a).trans (Real.exp_le_exp.mpr ha)))
  have hc := (Nat.cast_le (α := ℝ)).mpr cert
  push_cast at hc
  linarith only [hc]

/-- The exponential comparison already implies positivity of the log input. -/
theorem log_lower_grid (x y : ℝ) (a : ℤ) (b : ℕ)
    (ha : y ≤ (a:ℝ)/10^16) (hb : (b:ℝ)/10^16 ≤ x)
    (cert : 10^56 ≤ expFloor (-a) * b) : y ≤ Real.log x := by
  have h := exp_upper_grid y x a b ha hb cert
  exact (Real.le_log_iff_exp_le ((Real.exp_pos y).trans_le h)).mpr h

end Page
