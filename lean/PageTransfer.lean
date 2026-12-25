module

public import PageVariational

@[expose] public section

/-! Transfer of a bound on reweighted rows to a bound on the response. -/

open Finset Profile
namespace Page

variable {I V : Type} [Fintype I] [Fintype V]

/-- Factor a nonnegative measure as a law times its mass. At zero mass we
can use the original law. In that case even the set Y may be empty. -/
private theorem transfer_normalize (ν : Law V) (Y : Finset V) (w : V → ℝ) (a : ℝ)
    (hw : ∀ y, 0 ≤ w y) (hs : ∀ y ∉ Y, w y = 0) (ha : ∑ y, w y = a) :
    ∃ ρ : Law V, (a ≠ 0 → Supported ρ Y) ∧ ∀ y, w y = ρ.w y * a := by
  by_cases hz : a = 0
  · have he := (sum_eq_zero_iff_of_nonneg (fun y _ => hw y)).mp (ha.trans hz)
    refine ⟨ν, fun h => (h hz).elim, fun y => ?_⟩
    rw [hz, mul_zero, he y (mem_univ y)]
  · have h0 : 0 ≤ a := ha ▸ sum_nonneg fun y _ => hw y
    let ρ : Law V :=
      { w := fun y => w y / a
        nonneg := fun y => div_nonneg (hw y) h0
        total := by simp only [div_eq_mul_inv, ← sum_mul, ha, mul_inv_cancel₀ hz] }
    refine ⟨ρ, fun _ y hy => ?_, fun y => (div_mul_cancel₀ (w y) hz).symm⟩
    change w y / a = 0
    rw [hs y hy, zero_div]

/-- Positive parts give a one-sided comparison even on rows with a
nonpositive original entry. Only the positive case needs cancellation. -/
private theorem transfer_clip {b d t a : ℝ} (ha : 0 ≤ a)
    (he : 0 < b → b * d = t * a) :
    max 0 b * max 0 d ≤ max 0 t * a := by
  rcases le_or_gt b 0 with hb | hb
  · rw [max_eq_left hb, zero_mul]
    exact mul_nonneg (le_max_left _ _) ha
  · rw [max_eq_right hb.le, mul_max_of_nonneg _ _ hb.le, mul_zero, he hb,
        max_mul_of_nonneg _ _ ha, zero_mul]

private theorem transfer_row (n : ℕ) (B : I → V → V → ℝ) (ν ρ : I → Law V)
    (h : I → ℝ) (f : I → V → ℝ) (i : V)
    (hh : ∀ j, 0 < h j) (hf : ∀ j y, 0 ≤ f j y)
    (fac : ∀ j y, (ν j).w y * (f j y) ^ (1 / h j) =
      (ρ j).w y * (ν j).E (fun z => (f j z) ^ (1 / h j))) :
    row n B ν h i * response n B ν h f i ≤ row n B ρ h i * costProduct n ν h f := by
  unfold row response costProduct
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun j _ => mul_nonneg (pow_nonneg (le_max_left _ _) _)
    (pow_nonneg (le_max_left _ _) _)) ?_
  intro j _
  have ha := (ν j).ge_zero (fun y => Real.rpow_nonneg (hf j y) (1 / h j))
  rw [tariff, Real.rpow_mul_natCast ha, ← mul_pow, ← mul_pow]
  apply pow_le_pow_left₀ (mul_nonneg (le_max_left _ _) (le_max_left _ _))
  apply transfer_clip (Real.rpow_nonneg ha _)
  intro hb
  unfold dot quotient entry
  unfold entry at hb
  rw [mul_sum, sum_mul]
  refine sum_congr rfl ?_
  intro y _
  rw [← mul_assoc, mul_div_cancel₀ _ hb.ne']
  have hy := congrArg (fun x : ℝ => x ^ h j) (fac j y)
  rw [Real.mul_rpow ((ν j).nonneg y) (Real.rpow_nonneg (hf j y) _),
      ← Real.rpow_mul (hf j y), div_mul_cancel₀ _ (hh j).ne', Real.rpow_one,
      Real.mul_rpow ((ρ j).nonneg y) ha] at hy
  rw [mul_right_comm _ (B j i y), hy, mul_right_comm _ _ (B j i y)]

/-- Renormalize each tilted column and apply the row bound on Z. -/
theorem transfer : TransferClaim := by
  intro I V _ _ _ _ n B h X Z Y μ ν f L hn hh hX hμ hf hs hbound
  let a := fun j => (ν j).E (fun y => (f j y) ^ (1 / h j))
  have ha (j : I) : 0 ≤ a j :=
    (ν j).ge_zero (fun y => Real.rpow_nonneg (hf j y) _)
  have hnorm (j : I) : ∃ ρ : Law V, (a j ≠ 0 → Supported ρ (Y j)) ∧
      ∀ y, (ν j).w y * (f j y) ^ (1 / h j) = ρ.w y * a j := by
    refine transfer_normalize (ν j) (Y j)
      (fun y => (ν j).w y * (f j y) ^ (1 / h j)) (a j) ?_ ?_ rfl
    · exact fun y => mul_nonneg ((ν j).nonneg y) (Real.rpow_nonneg (hf j y) _)
    · intro y hy
      rcases hs j y hy with hw | hfy
      · rw [hw, zero_mul]
      · rw [hfy, Real.zero_rpow (one_div_pos.mpr (hh j)).ne', mul_zero]
  choose ρ hρ fac using hnorm
  have hc : 0 ≤ costProduct n ν h f :=
    prod_nonneg fun j _ => Real.rpow_nonneg (ha j) _
  refine le_of_mul_le_mul_right ?_ hX
  calc
    _ ≤ rows n B ρ h Z * costProduct n ν h f := by
      change _ ≤ (∑ i ∈ Z, row n B ρ h i) * costProduct n ν h f
      rw [sum_mul, sum_mul]
      refine sum_le_sum fun i _ => ?_
      rw [hμ i]
      split
      · rw [mul_right_comm, div_mul_cancel₀ _ hX.ne']
        exact transfer_row n B ν ρ h f i hh hf fac
      · rw [zero_mul, zero_mul]
        exact mul_nonneg (prod_nonneg fun j _ => pow_nonneg (le_max_left _ _) _) hc
    _ ≤ L * costProduct n ν h f * rows n B ν h X := by
      by_cases hpos : ∀ j, a j ≠ 0
      · rw [mul_right_comm L]
        exact mul_le_mul_of_nonneg_right (hbound ρ fun j => hρ j (hpos j)) hc
      · obtain ⟨j, hj⟩ := not_forall.mp hpos
        have hz : costProduct n ν h f = 0 := by
          refine prod_eq_zero (mem_univ j) ?_
          change a j ^ (h j * (n : ℝ)) = 0
          rw [not_ne_iff.mp hj, Real.zero_rpow (mul_pos (hh j) (Nat.cast_pos.mpr hn)).ne']
        rw [hz, mul_zero, mul_zero, zero_mul]

end Page
