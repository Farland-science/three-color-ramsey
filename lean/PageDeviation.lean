module

public import PageColumn
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.Convex.Jensen

@[expose] public section

/-! Variational concentration for one column. The row coefficients may be signed.
We differentiate only the tariff, using the supporting line of the positive-part
power as the lower comparison. -/

open Finset Real Profile Filter Topology
noncomputable section
namespace Page
open scoped Classical

variable {V : Type} [Fintype V] {μ ν : Law V} {Y : Finset V} {d : V → V → ℝ}
  {J h η : ℝ} {n : ℕ}

private theorem deviation_tangent (n : ℕ) (x : ℝ) :
    1 + n * (x - 1) ≤ (max 0 x)^n := by
  have hx : 0 ≤ max 0 x := le_max_left _ _
  exact le_trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (sub_le_sub_right (le_max_right 0 x) 1) (Nat.cast_nonneg n)) 1)
    (one_add_mul_sub_le_pow (by linarith only [hx]) n)

private theorem deviation_tariff_deriv (ν : Law V) (g : V → ℝ) (hh : h ≠ 0) (n : ℕ) :
    HasDerivAt (fun t : ℝ => tariff ν h n (fun y => 1 + t * g y)) (n * ν.E g) 0 := by
  have hd : HasDerivAt (fun t : ℝ => ν.E (fun y => (1 + t * g y) ^ (1/h)))
      (ν.E g * (1/h)) 0 := by
    rw [← ν.rightScale]
    unfold Law.E
    apply HasDerivAt.fun_sum (A := fun y (t : ℝ) => ν.w y * (1 + t * g y) ^ (1/h))
    intro y _
    have ha := ((hasDerivAt_id' (0 : ℝ)).mul_const (g y)).const_add 1
    simpa only [one_mul, zero_mul, add_zero, Real.one_rpow, mul_one] using
      (ha.rpow_const (p := 1/h) (Or.inl (by simp))).const_mul (ν.w y)
  have hd' := hd.rpow_const (p := h*n) (Or.inl (by simp))
  have hc : ν.E g * (1/h) * (h*n) = n * ν.E g := by field_simp
  simpa only [tariff, zero_mul, add_zero, Real.one_rpow, Law.const, mul_one, hc] using hd'

private theorem deviation_perturb (st : Stationary μ ν Y d h η n)
    (g : V → ℝ) (t : ℝ) (ht : ∀ y, 0 ≤ 1 + t * g y) :
    1 + t * (n * μ.E (fun i => dot (d i) g)) ≤ tariff ν h n (fun y => 1 + t * g y) := by
  refine le_trans ?_ (st.optimal _ ht)
  calc
    _ = μ.E (fun i => 1 + t * (n * dot (d i) g)) := by
      rw [μ.add, μ.const, μ.scale, μ.scale]
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      rcases (μ.nonneg i).eq_or_lt with hi | hi
      · simp only [← hi, zero_mul, le_refl]
      apply mul_le_mul_of_nonneg_left _ hi.le
      have he : dot (d i) (fun y => 1 + t * g y) = 1 + t * dot (d i) g := by
        simp only [dot, mul_add, mul_one, sum_add_distrib, st.one i hi, mul_sum, mul_left_comm t]
      dsimp only
      rw [he]
      convert deviation_tangent n (1 + t * dot (d i) g) using 1
      ring

/-- The signed row functional has the prescribed column marginal in every real direction. -/
theorem Stationary.mean_dot (st : Stationary μ ν Y d h η n) (hn : 0 < n)
    (hh : h ≠ 0) (g : V → ℝ) : μ.E (fun i => dot (d i) g) = ν.E g := by
  let b := n * μ.E (fun i => dot (d i) g)
  have hm : IsLocalMin
      (fun t : ℝ => tariff ν h n (fun y => 1 + t * g y) - (1 + t * b)) 0 := by
    have hp : ∀ᶠ t : ℝ in 𝓝 0, ∀ y, 0 < 1 + t * g y := by
      refine eventually_all.mpr fun y => ?_
      exact continuousAt_const.eventually_lt
        (continuousAt_const.add (continuousAt_id.mul continuousAt_const)) (by simp)
    filter_upwards [hp] with t ht
    simp only [zero_mul, add_zero, show tariff ν h n (fun _ => 1) = 1 by simp [tariff],
      sub_self, sub_nonneg]
    exact deviation_perturb st g t (fun y => (ht y).le)
  have hb : HasDerivAt (fun t : ℝ => 1 + t * b) b 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const b).const_add 1
  have he := hm.hasDerivAt_eq_zero ((deviation_tariff_deriv ν g hh n).sub hb)
  exact mul_left_cancel₀ (show (n : ℝ) ≠ 0 by positivity) (sub_eq_zero.mp he).symm

/-- Restriction and the signed mean identity imply the column mass bound.
Zero mass costs nothing, even when the set of columns is empty. -/
theorem Stationary.cut (st : Stationary μ ν Y d (H J n) η n) (hJ : 0 < J)
    (hn : J < n) : Cut ν Y J η := by
  have hn' : 0 < (n : ℝ) := hJ.trans hn
  have hh : 0 < H J n := sub_pos.mpr ((div_lt_one hn').mpr hn)
  intro S hS
  have hm : 0 ≤ mass ν S := sum_nonneg fun i _ => ν.nonneg i
  rcases hm.eq_or_lt with hz | hp
  · rw [← hz, Real.zero_rpow hJ.ne']
    exact Real.rpow_nonneg (by positivity) _
  have hne : S.Nonempty := by
    by_contra hem
    simp [mass, Finset.not_nonempty_iff_eq_empty.mp hem] at hp
  have he : μ.E (fun i => ∑ y ∈ S, d i y) = mass ν S := by
    simpa [Law.E, dot, mass, mul_ite, sum_ite_mem] using
      st.mean_dot (Nat.cast_pos.mp hn') hh.ne' (fun y => if y ∈ S then 1 else 0)
  have hj : mass ν S ^ n ≤ μ.E (fun i => (max 0 (∑ y ∈ S, d i y))^n) := by
    refine le_trans (pow_le_pow_left₀ hm
      (he.symm.le.trans (μ.mono (fun i => le_max_right 0 (∑ y ∈ S, d i y)))) n) ?_
    exact (convexOn_pow n).map_sum_le (fun i _ => μ.nonneg i) μ.total
      (fun i _ => le_max_left 0 (∑ y ∈ S, d i y))
  apply (mul_le_mul_iff_of_pos_right (Real.rpow_pos_of_pos hp (H J n * n))).mp
  rw [← Real.rpow_add hp, show J + H J n * n = (n : ℝ) by
    unfold H
    field_simp
    ring, Real.rpow_natCast]
  exact hj.trans (st.restrict S hS hne)

/-- The normalizing factor in the column test forces its mean to be at least one. -/
theorem one_le_E_tweak (ν : Law V) (h : ℝ) : 1 ≤ ν.E (tweak ν h) := by
  unfold tweak
  rw [ν.scale]
  calc
    1 = (∑ y, ν.w y)^2 := by rw [ν.total, one_pow]
    _ ≤ _ := by
      refine sum_sq_le_sum_mul_sum_of_sq_le_mul univ
        (f := fun y => (ν.w y)^h) (g := fun y => ν.w y * (ν.w y)^(1-h))
        (fun y _ => Real.rpow_nonneg (ν.nonneg y) _)
        (fun y _ => mul_nonneg (ν.nonneg y) (Real.rpow_nonneg (ν.nonneg y) _)) ?_
      intro y _
      apply le_of_eq
      rcases (ν.nonneg y).eq_or_lt with hz | hp
      · simp [← hz]
      rw [mul_left_comm, ← Real.rpow_add hp, add_sub_cancel, Real.rpow_one, sq]

/-- Uniform cost of a deviation by more than τ in the variable n(z-1). -/
def deviationCost (τ : ℝ) : ℝ := if τ ≤ 2 then τ^2 / 4 else τ - 1

theorem deviationCost_pos {τ : ℝ} (hτ : 0 < τ) : 0 < deviationCost τ := by
  unfold deviationCost
  split
  · positivity
  · linarith

private theorem deviation_half (hn : 2 ≤ n) (z : ℝ) :
    1 + n * (z - 1) / 2 ≤ (max 0 z)^((n : ℝ)/2) := by
  have hp : 1 ≤ (n : ℝ)/2 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hz := le_max_left (0 : ℝ) z
  calc
    _ = 1 + (n : ℝ)/2 * (z - 1) := by ring
    _ ≤ 1 + (n : ℝ)/2 * (max 0 z - 1) := by
      gcongr
      exact le_max_right _ _
    _ ≤ _ := by
      simpa only [add_sub_cancel] using
        one_add_mul_self_le_rpow_one_add (s := max 0 z - 1) (by linarith) hp

private theorem deviation_gap {τ x u : ℝ} (hτ : 0 < τ) (hb : τ < |x|)
    (hu : 1 + x/2 ≤ u) : 1 + x + deviationCost τ ≤ u^2 := by
  unfold deviationCost
  by_cases hx : 0 ≤ 1 + x/2
  · have hs := pow_le_pow_left₀ hx hu 2
    have ht : τ^2 ≤ x^2 := sq_le_sq.mpr ((abs_of_pos hτ).trans_le hb.le)
    split
    · linarith only [ht, hs]
    · linarith only [ht, hs, sq_nonneg (τ - 2)]
  · rw [abs_of_neg (by linarith : x < 0)] at hb
    split
    · next h => nlinarith [sq_nonneg u]
    · linarith [sq_nonneg u]

/-- Bernoulli at the real exponent n/2 works for odd as well as even n.
The linear branch handles the far negative tail, including negative row ratios. -/
theorem deviation_deficit (hn : 2 ≤ n) {τ : ℝ} (hτ : 0 < τ) (z : ℝ) :
    1 + n * (z - 1) + deviationCost τ * pin (τ < n * |z - 1|) ≤ (max 0 z)^n := by
  by_cases hb : τ < n * |z - 1|
  · rw [pin, ite_eq_left hb, mul_one]
    have hb' : τ < |(n : ℝ) * (z - 1)| := by
      rwa [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have hg := deviation_gap hτ hb' (deviation_half hn z)
    rw [← Real.rpow_mul_natCast (le_max_left 0 z),
      show (n : ℝ)/2 * (↑(2 : ℕ) : ℝ) = n by norm_num, Real.rpow_natCast] at hg
    exact hg
  · rw [pin, ite_eq_right hb, mul_zero, add_zero]
    exact deviation_tangent n z

/-- Quantitative bound for any nonnegative test, before invoking the moment law. -/
theorem Stationary.deviation_bound (st : Stationary μ ν Y d h η n) (hn : 2 ≤ n)
    (hh : h ≠ 0) {τ : ℝ} (hτ : 0 < τ) (f : V → ℝ) (hf : ∀ y, 0 ≤ f y) :
    1 + n * (ν.E f - 1) +
      deviationCost τ * μ.E (fun i => pin (τ < n * |dot (d i) f - 1|)) ≤ tariff ν h n f := by
  have hd := (μ.mono (fun i => deviation_deficit hn hτ (dot (d i) f))).trans
    (st.optimal f hf)
  rw [μ.add, μ.add, μ.const, μ.scale, μ.sub, μ.const, μ.scale,
    st.mean_dot (by omega) hh] at hd
  exact hd

/-- At the tweak the linear term is nonnegative. -/
theorem Stationary.tweak_deviation (st : Stationary μ ν Y d h η n) (hn : 2 ≤ n)
    (hh : h ≠ 0) {τ : ℝ} (hτ : 0 < τ) :
    1 + deviationCost τ * μ.E (fun i => pin (τ < n * |dot (d i) (tweak ν h) - 1|)) ≤
      tariff ν h n (tweak ν h) := by
  have hf : ∀ y, 0 ≤ tweak ν h y := fun y =>
    mul_nonneg (sum_nonneg fun i _ => Real.rpow_nonneg (ν.nonneg i) _)
      (Real.rpow_nonneg (ν.nonneg y) _)
  refine le_trans ?_ (st.deviation_bound hn hh hτ _ hf)
  exact add_le_add_left (le_add_of_nonneg_right
    (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr (one_le_E_tweak ν h)))) _

/-- Uniform concentration without a parity restriction on the exponent. -/
theorem deviation_all (momentLaw : MomentClaim) (J η δ τ : ℝ)
    (hη : 0 < η) (hJ : η < J) (hδ : 0 < δ) (hτ : 0 < τ) :
    ∀ᶠ n : ℕ in atTop,
      ∀ {V : Type} [Fintype V] [DecidableEq V] (μ ν : Law V)
        (Y : Finset V) (d : V → V → ℝ), Y.Nonempty → Supported ν Y →
      Stationary μ ν Y d (H J n) η n →
      μ.E (fun i => pin (τ < n * |dot (d i) (tweak ν (H J n)) - 1|)) ≤ δ := by
  have hc := deviationCost_pos hτ
  have hm := momentLaw J η (deviationCost τ * δ) hη hJ (mul_pos hc hδ)
  filter_upwards [hm, eventually_ge_atTop 2,
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop J)] with n hmoment hn hJn
  intro V _ _ μ ν Y d hY hs st
  have hJ' := hη.trans hJ
  have hh : 0 < H J n := sub_pos.mpr ((div_lt_one (hJ'.trans hJn)).mpr hJn)
  have ht := hmoment ν Y hY hs (st.cut hJ' hJn)
  exact (mul_le_mul_iff_of_pos_left hc).mp
    (le_of_add_le_add_left ((st.tweak_deviation hn hh.ne' hτ).trans ht))

theorem deviation (momentLaw : MomentClaim) : DeviationClaim := by
  intro J η δ τ hη hJ hδ hτ
  filter_upwards [deviation_all momentLaw J η δ τ hη hJ hδ hτ] with n hn
  intro _ V _ _ μ ν Y d
  exact hn μ ν Y d

end Page
