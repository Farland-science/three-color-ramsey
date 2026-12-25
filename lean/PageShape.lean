module

public import PageEngine

@[expose] public section

/-! The entropy charge has a supporting line of nonpositive slope at
each admissible density. Two fixed shifts control both tails of a row law. -/

open Real Profile Filter
noncomputable section
namespace Page
open scoped Classical

/-- Tangent inequality for x log x, including x = 0. -/
private theorem entropyF_log {x b : ℝ} (hx : 0 ≤ x) (hb : 0 < b) :
    x * (log b - log x) ≤ b - x := by
  rcases hx.eq_or_lt with h | h
  · simpa [← h] using hb.le
  rw [← Real.log_div hb.ne' h.ne']
  apply (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hb h)) hx).trans
  rw [mul_sub, mul_div_cancel₀ _ h.ne', mul_one]

theorem positive_ratio {p z : ℝ} (hp : 0 < p) (h : Guard p z) (hz : z ≤ 1) :
    0 < 1-z+z/p := by
  rcases h with h | ⟨h,hw⟩
  · rcases h.eq_or_lt with he | he
    · rw [← he]; norm_num
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hz) (div_pos he hp)
  · apply pos_of_mul_pos_left _ hp.le
    rw [add_mul,div_mul_cancel₀ _ hp.ne']
    linarith only [mul_le_mul_of_nonneg_left h.le (sub_nonneg.mpr hz),hw]

/-- Use the tangent at b = 1-z+z/p twice. The comparison at 1-z
gives the sign of the slope, and the comparison at 1-z+z/q gives support. -/
private theorem entropyF_support {z p : ℝ} (hz : -(300/1000) ≤ z) (hz' : z ≤ 1) (hp : 24/100 < p) :
    ∃ m : ℝ, m ≤ 0 ∧ ∀ q : ℝ, 24/100 < q → entropy p z + (q - p) * m ≤ entropy q z := by
  let b := 1 - z + z / p
  have ha : 0 ≤ 1 - z := sub_nonneg.mpr hz'
  have hpp : 0 < p := lt_trans (by norm_num) hp
  have hb : 0 < b := positive_ratio hpp (Or.inr ⟨hp,hz⟩) hz' 
  refine ⟨(1-z) * (log b - log (1-z)) - (b - (1-z)),
    sub_nonpos.mpr (entropyF_log ha hb), ?_⟩
  intro q hq
  have hqq : 0 < q := lt_trans (by norm_num) hq
  have h := mul_le_mul_of_nonneg_left
    (entropyF_log (positive_ratio hqq (Or.inr ⟨hq,hz⟩) hz').le hb) hqq.le
  have hp' : p * b = p + (1-p)*z := by
    dsimp only [b]
    rw [mul_add, mul_div_cancel₀ _ hpp.ne']
    ring
  have hq' : q * (1-z+z/q) = q + (1-q)*z := by
    rw [mul_add, mul_div_cancel₀ _ hqq.ne']
    ring
  rw [← mul_assoc, hq', mul_sub q b, hq'] at h
  unfold entropy
  linarith only [h, hp']

theorem entropy_shape : AffineEntropyClaim := by
  intro z hz hz'
  have hc := convex_Ioi (𝕜 := ℝ) (24/100 : ℝ)
  refine ⟨?_, hc, ?_⟩
  · intro p hp q hq hpq
    obtain ⟨m, hm, hs⟩ := entropyF_support hz hz' hq
    exact (le_add_of_nonneg_right
      (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hpq) hm)).trans (hs p hp)
  · intro p hp q hq a b ha hb hab
    have hr := hc hp hq ha hb hab
    simp only [smul_eq_mul] at hr ⊢
    let r := a * p + b * q
    obtain ⟨m, _, hs⟩ := entropyF_support hz hz' hr
    calc
      entropy r z = a * (entropy r z + (p-r)*m) + b * (entropy r z + (q-r)*m) := by
        have he := congrArg (fun t : ℝ => t * (entropy r z - r*m)) hab
        dsimp only [r] at he ⊢
        linarith only [he]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hs p hp) ha)
        (mul_le_mul_of_nonneg_left (hs q hq) hb)

/-- The two test bases dominate the bad event. The common gain is
the one on the upper tail, a*(τ - a*(1+τ)). No sign condition on u. -/
private theorem entropyF_pair {τ a : ℝ} (hτ : 0 < τ) (ha : 0 < a) (ha' : a ≤ 1/20)
    (hg : 0 < τ - a*(1+τ)) (n : ℕ) (u : ℝ) :
    (1 + a*(τ - a*(1+τ)))^n * pin (τ < |u-1|) ≤
      ((1-a) * max 0 (1+(1-(1-a))*u))^n + ((1+a) * max 0 (1+(1-(1+a))*u))^n := by
  have hm : 0 ≤ 1-a := by linarith only [ha']
  have hp : 0 ≤ 1+a := by positivity
  have hm' := pow_nonneg (mul_nonneg hm (le_max_left 0 (1+(1-(1-a))*u))) n
  have hp' := pow_nonneg (mul_nonneg hp (le_max_left 0 (1+(1-(1+a))*u))) n
  unfold pin
  split
  next hu =>
    rw [mul_one]
    rcases lt_abs.mp hu with hu | hu
    · refine le_trans ?_ (le_add_of_nonneg_right hp')
      refine pow_le_pow_left₀ (by positivity) ?_ n
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) hm)
      linarith only [mul_le_mul_of_nonneg_left hu.le (mul_nonneg hm ha.le)]
    · refine le_trans ?_ (le_add_of_nonneg_left hm')
      refine pow_le_pow_left₀ (by positivity) ?_ n
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) hp)
      linarith only [mul_le_mul_of_nonneg_left hu.le (mul_nonneg hp ha.le),
        mul_nonneg (sq_nonneg a) hτ.le]
  next =>
    rw [mul_zero]
    exact add_nonneg hm' hp'

theorem small_shift : SmallShift := by
  intro δ τ hδ hτ
  -- Maximize the common quadratic gain subject to the allowed shift size.
  let a := min (1/20 : ℝ) (τ/(2*(1+τ)))
  have ha : 0 < a := lt_min (by norm_num) (by positivity)
  have ha' : a ≤ 1/20 := min_le_left _ _
  have hg : 0 < τ - a*(1+τ) := by
    have hh : a ≤ τ/(2*(1+τ)) := min_le_right _ _
    linarith only [hτ, (le_div_iff₀ (by positivity : 0 < 2*(1+τ))).mp hh]
  let r := 1 + a*(τ - a*(1+τ))
  have hr : 1 < r := lt_add_of_pos_right _ (mul_pos ha hg)
  have hn := (tendsto_pow_atTop_atTop_of_one_lt hr).eventually (eventually_ge_atTop (2/δ))
  filter_upwards [hn] with n hn
  intro V _ μ u h
  have h₁ := h (1-a) (by linarith only [ha']) (by linarith only [ha])
  have h₂ := h (1+a) (by linarith only [ha]) (by linarith only [ha'])
  have hE := μ.mono (fun i => entropyF_pair hτ ha ha' hg n (u i))
  rw [μ.scale, μ.add] at hE
  refine le_of_mul_le_mul_left ?_ (pow_pos (zero_lt_one.trans hr) n)
  calc
    r^n * μ.E (fun i => pin (τ < |u i - 1|)) ≤ 1 + 1 := hE.trans (add_le_add h₁ h₂)
    _ = 2 := by norm_num
    _ ≤ r^n * δ := (div_le_iff₀ hδ).mp hn

end Page
