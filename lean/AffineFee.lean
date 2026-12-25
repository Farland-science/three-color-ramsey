module

public import AffinePair

@[expose] public section

/-! Soundness of the affine pair fee at one endpoint.
Adapted from PageFeeSound with direct prices and the eight-unit mass allowance. -/
open Page.Cells Page.Checked
namespace Page.Affine

private theorem affFee_metadata (i : Fin 6) :
    (ppm (constants i).tilt).val = (Twin.polys i).tilt ∧
    (ppm (constants i).beta).val = (Twin.polys i).beta ∧
    (ppm (constants i).g).val = (Twin.polys i).g ∧
    (cents (constants i).C).val = (Twin.polys i).C ∧
    0 < (ppm (constants i).tilt).val ∧ (ppm (constants i).tilt).val < 1 ∧
    0 < (ppm (constants i).beta).val ∧ (ppm (constants i).beta).val < 1 ∧
    0 ≤ (ppm (constants i).g).val := by
  fin_cases i <;> norm_num [constants, Twin.polys, ppm, cents]

private theorem affFee_money (r : Raw 2) (c : Col) :
    (money (r.price c)).val = r.a c := by
  simp only [money, Fr.val_frac, Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat, Raw.a]

private theorem affFee_amount (r : Raw 2) (j : Fin 2) :
    (amount (r.comb j).mass).val = r.t j := by
  simp only [amount, Fr.val_frac, Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat, Raw.t]

/-- Cancel the mass in the slope. The log is bounded below since its
coefficient is negative, and the other column's entropy is bounded above. -/
private theorem affFee_active (a : ℝ) {j k l L D d : ℝ} (hj : 0 < j) (hk : 0 < k)
    (hl : l < L) (hd : D ≤ d) :
    -j * (a / j + L) + k * D < -a - j * l + k * d := by
  have heq : -j * (a / j + L) = -a - j * L := by
    rw [neg_mul, mul_add, mul_comm j (a / j), div_mul_cancel₀ _ hj.ne']
    ring
  rw [heq]
  exact add_lt_add_of_lt_of_le (sub_lt_sub_left (mul_lt_mul_of_pos_left hl hj) _)
    (mul_le_mul_of_nonneg_left hd hk.le)

private theorem affFee_exp {a : ℤ} (hx : 0 < (under (-a)).val) :
    Real.exp (scalar a).val ≤ 1 / (under (-a)).val := by
  have h := one_div_le_one_div_of_le hx (under_le (-a))
  rw [scalar_val, Int.cast_neg, neg_div, Real.exp_neg, one_div, inv_inv] at h
  rwa [scalar_val]

/-- Strict log witnesses give a strict upper bound on the charge even
before comparing the rational sum with the budget. -/
private theorem affFee_bound {g A B D : ℝ} {a b c : ℤ} (hg : 0 ≤ g)
    (hx : 0 < (under (-a)).val) (hy : 0 < (under (-b)).val) (hz : 0 < (under (-c)).val)
    (ha : A < (scalar a).val) (hb : B < (scalar b).val) (hc : D ≤ (scalar c).val) :
    Real.exp A + Real.exp B + g * Real.exp D <
      1 / (under (-a)).val + 1 / (under (-b)).val + g * (1 / (under (-c)).val) :=
  add_lt_add_of_lt_of_le
    (add_lt_add ((Real.exp_lt_exp.mpr ha).trans_le (affFee_exp hx))
      ((Real.exp_lt_exp.mpr hb).trans_le (affFee_exp hy)))
    (mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr hc).trans (affFee_exp hz)) hg)

private theorem affFee_clear {x y z g r C : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : y*z + x*z + g*x*y + r*x*y*z < C*x*y*z) :
    1/x + 1/y + g*(1/z) + r < C := by
  field_simp
  linarith only [h]

private theorem affFee_paid {g C : Fr} {a b c : ℤ} {A B D : ℝ}
    (hg : 0 ≤ g.val) (h : paid g C a b c = true)
    (ha : A < (scalar a).val) (hb : B < (scalar b).val) (hc : D ≤ (scalar c).val) :
    Real.exp A + Real.exp B + g.val * Real.exp D + 4*2^8/10^11 < C.val := by
  simp only [paid, Bool.and_eq_true, smaller_iff, Fr.val_integer, Int.cast_zero,
    Fr.val_add, Fr.val_mul] at h
  obtain ⟨⟨⟨hx, hy⟩, hz⟩, hsum⟩ := h
  have hr : (Fr.frac (4*2^8) (10^11)).val = 4*2^8/10^11 := by norm_num
  rw [hr] at hsum
  exact (add_lt_add_of_lt_of_le (affFee_bound hg hx hy hz ha hb hc) le_rfl).trans
    (affFee_clear hx hy hz hsum)

theorem fee_sound (divRule : Page.Checked.DivSound) : FeeSound := by
  intro S m r z l h hj hk hu hu1 hv hv1
  have hv' : 0 < (fraction S - fraction z).val := by rwa [Fr.val_sub]
  have hv1' : (fraction S - fraction z).val ≤ 1 := by rwa [Fr.val_sub]
  obtain ⟨ht, hβ, hg, hC, ht0, ht1, hβ0, hβ1, hg0⟩ := affFee_metadata m
  simp only [checkFee, Bool.and_eq_true, atMost_iff, Fr.val_add, Fr.val_sub, Fr.val_mul,
    Fr.val_neg, affFee_money, affFee_amount] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hlu, hlv⟩, htu⟩, htv⟩, hbu⟩, hbv⟩, ha⟩, hb⟩, hc⟩, hp⟩ := h
  have dtu := divRule _ _ _ hu hu1 ht0 ht1 htu
  have dtv := divRule _ _ _ hv' hv1' ht0 ht1 htv
  have dbu := divRule _ _ _ hu hu1 hβ0 hβ1 hbu
  have dbv := divRule _ _ _ hv' hv1' hβ0 hβ1 hbv
  have A := (affFee_active (r.a 0) hj hk (log_lower hlu) dtv).trans_le ha
  have B := (affFee_active (r.a 1) hk hj (log_lower hlv) dtu).trans_le hb
  have D := (add_le_add (add_le_add (le_refl (-r.a 2))
    (mul_le_mul_of_nonneg_left dbu hj.le)) (mul_le_mul_of_nonneg_left dbv hk.le)).trans hc
  have hsum := affFee_paid hg0 hp A B D
  rw [Fr.val_sub, ht, hβ, hg, hC] at hsum
  exact hsum

end Page.Affine
