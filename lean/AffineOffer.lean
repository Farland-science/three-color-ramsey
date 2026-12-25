module

public import PageTerms

@[expose] public section

/-! Convert the scalar price tests to a one-column comparison, then use
the same set for rows and columns to obtain the first-profile walk. -/

open Real

namespace Page

/-- The two tangent bounds can hold with equality. The active color
supplies the strict slack even when the other colors spend their full budget. -/
theorem offer (singleRule : OneClaim) : OfferClaim := by
  intro p A t a b y z hp hp' hA ht ha hb hy hy' hz hz' hactive hother
  let m := y * (1 - z) / z
  let L := exp (-m)
  let d := (1 - z) * (-m - 1)
  let β := exp d / z
  have hm : 0 < m := div_pos (mul_pos hy (sub_pos.mpr hz')) hz
  have hmz : m * z = y * (1 - z) := div_mul_cancel₀ _ hz.ne'
  have hL : 0 < L := exp_pos _
  have hβ : 0 < β := div_pos (exp_pos _) hz
  have hlog : log L = -m := log_exp _
  have hβz : β * z = exp d := div_mul_cancel₀ _ hz.ne'
  refine singleRule p A t a b z β L (L * (1 + m)) hp hp' hA ht ha hb hz hz'.le
    hβ hL (mul_pos hL (add_pos one_pos hm)) ?_ ?_ ?_
  · rw [hlog, sub_neg_eq_add]
  · apply le_of_eq
    rw [hβz, log_div hL.ne' (exp_pos d).ne', hlog, log_exp]
    dsimp only [d]
    field_simp
    ring
  · change -log (1 - y) + m < t * (A + log p) at hactive
    have hred : exp (-t * (A + log p)) < (1 - y) * L := by
      calc
        _ < exp (log (1 - y) + -m) := exp_lt_exp.mpr (by linarith only [hactive])
        _ = _ := by rw [exp_add, exp_log (sub_pos.mpr hy')]
    have hfree : β * (exp (-a) + exp (-b)) * exp (t * entropy p z) ≤ L * y / z := by
      calc
        _ ≤ β * exp (log y + (1 - y) * (1 - z) - t * entropy p z) *
              exp (t * entropy p z) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hother hβ.le) (exp_pos _).le
        _ = exp (d + (log y + (1 - y) * (1 - z) - t * entropy p z) +
              t * entropy p z) / z := by
            rw [exp_add, exp_add d, div_mul_eq_mul_div, div_mul_eq_mul_div]
        _ = exp (-m + log y) / z := by
            congr 2
            dsimp only [d]
            linarith only [hmz]
        _ = _ := by rw [exp_add, exp_log hy]
    calc
      _ < (1 - y) * L + L * y / z := add_lt_add_of_lt_of_le hred hfree
      _ = L * (1 + m) := by
        dsimp only [m]
        field_simp
        ring


end Page
