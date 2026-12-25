module

public import PageAim

@[expose] public section

/-!
# Two-value tilts on the full density domain

Adapted from PageTilt and the supporting-line proof in ThreeEntropy.
Divide both powered bases by exp (u log M), where M bounds the bases.
The remaining exponential has nonpositive argument, even when u is large.
This gives a finite estimate for every n > J and every M > 0.
-/

open Real Filter

namespace Page
namespace GeneralTilt

/-- The two quadratic Taylor polynomials at t and -t have product ≥ 1. -/
private lemma exp_neg_upper {t : ℝ} (ht : 0 ≤ t) :
    exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
  rw [exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos _)]
  have h : 0 ≤ 1 - t + t ^ 2 / 2 := by linarith only [sq_nonneg (t - 1)]
  calc
    1 ≤ (1 - t + t ^ 2 / 2) * (1 + t + t ^ 2 / 2) := by
      linarith only [sq_nonneg (t ^ 2)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (quadratic_le_exp_of_nonneg ht) h

/-- Keep the weight x attached to the log at zero. The maximum of
x log²(M/x) on (0,M] occurs at M/exp 2. -/
private lemma log_sq {x M : ℝ} (hx : 0 < x) (hxM : x ≤ M) :
    x * (log M - log x) ^ 2 / 2 ≤ 2 * M / exp 2 := by
  let t := (log M - log x) / 2
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr (log_le_log hx hxM)) (by norm_num)
  have he : t ≤ exp (t - 1) := by linarith only [add_one_le_exp (t - 1)]
  have hs := (sq_le_sq₀ ht (exp_pos _).le).mpr he
  rw [sq (exp _), ← exp_add,
    show t - 1 + (t - 1) = log M - log x - 2 by dsimp [t]; ring,
    exp_sub, exp_sub, exp_log (hx.trans_le hxM), exp_log hx] at hs
  have hh := mul_le_mul_of_nonneg_left hs hx.le
  rw [← mul_div_assoc, mul_div_cancel₀ _ hx.ne'] at hh
  dsimp [t] at hh
  rw [mul_div_assoc 2 M]
  linarith only [hh]

private lemma power {x u M : ℝ} (hx : 0 ≤ x) (hxM : x ≤ M) (hu : 0 ≤ u) :
    x ^ (1 + u) ≤ exp (u * log M) *
      (x + u * (x * log x - x * log M) + (2 * M / exp 2) * u ^ 2) := by
  rcases hx.eq_or_lt with rfl | hx
  · rw [zero_rpow (by positivity : (1 : ℝ) + u ≠ 0)]
    simp only [zero_mul, sub_zero, mul_zero, zero_add]
    positivity
  let t := u * (log M - log x)
  have ht : 0 ≤ t := mul_nonneg hu (sub_nonneg.mpr (log_le_log hx hxM))
  calc
    x ^ (1 + u) = exp (u * log M) * (x * exp (-t)) := by
      rw [Real.rpow_add hx, Real.rpow_one, Real.rpow_def_of_pos hx,
        mul_left_comm, ← exp_add, show u * log M + -t = log x * u by dsimp [t]; ring]
    _ ≤ exp (u * log M) * (x * (1 - t + t ^ 2 / 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (exp_neg_upper ht) hx.le)
        (exp_pos _).le
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      dsimp [t]
      linarith only [mul_le_mul_of_nonneg_right (log_sq hx hxM) (sq_nonneg u)]

/-- Use the normalized first order estimate at d. At D the change in
the normalized sum is bounded above by M |D - d|. -/
private lemma moment {a b d D u K M : ℝ} (hM : 0 < M)
    (ha : 0 ≤ a) (haM : a ≤ M) (hb : 0 ≤ b) (hbM : b ≤ M)
    (hd : 0 ≤ d) (hd1 : d ≤ 1) (hu : 0 ≤ u)
    (hmean : d * a + (1 - d) * b = 1)
    (hcost : d * (a * log a) + (1 - d) * (b * log b) ≤ K) :
    D * a ^ (1 + u) + (1 - D) * b ^ (1 + u) ≤
      exp (u * K + (2 * M / exp 2) * u ^ 2 + M * |D - d|) := by
  let E := exp (u * log M)
  let B := 2 * M / exp 2
  have hE : 0 < E := exp_pos _
  have hnom : d * a ^ (1 + u) + (1 - d) * b ^ (1 + u) ≤
      E * (1 + u * (K - log M) + B * u ^ 2) := by
    refine (add_le_add (mul_le_mul_of_nonneg_left (power ha haM hu) hd)
      (mul_le_mul_of_nonneg_left (power hb hbM hu) (sub_nonneg.mpr hd1))).trans ?_
    calc
      _ = E * ((d * a + (1 - d) * b) +
          u * (d * (a * log a) + (1 - d) * (b * log b) -
            (d * a + (1 - d) * b) * log M) + B * u ^ 2) := by dsimp [E, B]; ring
      _ ≤ _ := by
        rw [hmean, one_mul]
        exact mul_le_mul_of_nonneg_left (add_le_add
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub hcost le_rfl) hu))
          le_rfl) hE.le
  have htop : M ^ (1 + u) = E * M := by
    rw [Real.rpow_add hM, Real.rpow_one, Real.rpow_def_of_pos hM, mul_comm (log M), mul_comm M]
  have hdif : |a ^ (1 + u) - b ^ (1 + u)| ≤ E * M := by
    rw [← htop]
    exact abs_sub_le_iff.mpr
      ⟨(sub_le_self _ (Real.rpow_nonneg hb _)).trans (Real.rpow_le_rpow ha haM (by positivity)),
       (sub_le_self _ (Real.rpow_nonneg ha _)).trans (Real.rpow_le_rpow hb hbM (by positivity))⟩
  calc
    _ = (d * a ^ (1 + u) + (1 - d) * b ^ (1 + u)) +
        (D - d) * (a ^ (1 + u) - b ^ (1 + u)) := by ring
    _ ≤ E * (1 + u * (K - log M) + B * u ^ 2) + |D - d| * (E * M) := by
      refine add_le_add hnom ((le_abs_self _).trans ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hdif (abs_nonneg _)
    _ = E * ((u * (K - log M) + B * u ^ 2 + M * |D - d|) + 1) := by ring
    _ ≤ E * exp (u * (K - log M) + B * u ^ 2 + M * |D - d|) :=
      mul_le_mul_of_nonneg_left (add_one_le_exp _) hE.le
    _ = _ := by dsimp [E, B]; rw [← exp_add]; congr 1; ring

/-- Explicit finite error with no smallness assumption on J/(n-J). -/
private lemma two_point {J K a b d D M : ℝ} {n : ℕ} (hJ : 0 < J) (hn : J < n)
    (hM : 0 < M) (ha : 0 ≤ a) (haM : a ≤ M) (hb : 0 ≤ b) (hbM : b ≤ M)
    (hd : 0 ≤ d) (hd1 : d ≤ 1) (hD : 0 ≤ D) (hD1 : D ≤ 1)
    (hmean : d * a + (1 - d) * b = 1)
    (hcost : d * (a * log a) + (1 - d) * (b * log b) ≤ K) :
    (D * a ^ (1 / H J n) + (1 - D) * b ^ (1 / H J n)) ^ (H J n * n) ≤
      exp (J * K + (2 * M / exp 2) * J ^ 2 / (n - J) + M * (n - J) * |D - d|) := by
  have hn0 := hJ.trans hn
  have hm := sub_pos.mpr hn
  let u := J / (n - J)
  have hu : 0 ≤ u := (div_pos hJ hm).le
  have hprod : H J n * n = n - J := by
    rw [H, sub_mul, one_mul, div_mul_cancel₀ _ hn0.ne']
  have hinv : 1 / H J n = 1 + u := by
    rw [(eq_div_iff hn0.ne').mpr hprod, div_div_eq_mul_div, one_mul]
    dsimp [u]
    field_simp
    ring
  rw [hprod, hinv]
  have hbase := add_nonneg (mul_nonneg hD (Real.rpow_nonneg ha (1 + u)))
    (mul_nonneg (sub_nonneg.mpr hD1) (Real.rpow_nonneg hb (1 + u)))
  refine (Real.rpow_le_rpow hbase (moment hM ha haM hb hbM hd hd1 hu hmean hcost) hm.le).trans_eq ?_
  rw [← Real.exp_mul]
  congr 1
  have huJ : u * (n - J) = J := div_mul_cancel₀ _ hm.ne'
  calc
    _ = (u * (n - J)) * K + (2 * M / exp 2) * (u * (n - J)) * u +
        M * (n - J) * |D - d| := by ring
    _ = _ := by rw [huJ]; dsimp [u]; ring

private lemma mass_eq {d : ℝ} (hd : 0 < d) (z : ℝ) :
    d * (1 - z + z / d) = d + (1 - d) * z := by
  rw [mul_add, mul_div_cancel₀ _ hd.ne']
  ring

private lemma mean_eq {d : ℝ} (hd : 0 < d) (z : ℝ) :
    d * (1 - z + z / d) + (1 - d) * (1 - z) = 1 := by
  rw [mass_eq hd]
  ring

/-- Supporting line for x log x at a positive point, valid down to x = 0. -/
private lemma tangent {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) :
    x * (log a - log x) ≤ a - x := by
  rcases hx.eq_or_lt with h | h
  · simpa [← h] using ha.le
  rw [← Real.log_div ha.ne' h.ne']
  apply (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos ha h)) hx).trans
  rw [mul_sub, mul_div_cancel₀ _ h.ne', mul_one]

/-- Pool the atom of mass p with mass d-p at the second base.
Both tangent errors have the same sign, including when z = 0 or z = 1. -/
private lemma antitone {z p d : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hp : 0 < p) (hpd : p ≤ d) (hd1 : d ≤ 1) : entropy d z ≤ entropy p z := by
  have hd := hp.trans_le hpd
  let a := 1 - z + z / d
  let b := 1 - z
  let c := 1 - z + z / p
  have ha : 0 < a := by
    apply pos_of_mul_pos_right _ hd.le
    rw [show d * a = d + (1 - d) * z from mass_eq hd z]
    exact add_pos_of_pos_of_nonneg hd (mul_nonneg (sub_nonneg.mpr hd1) hz)
  have hb : 0 ≤ b := sub_nonneg.mpr hz1
  have hc : 0 ≤ c := add_nonneg hb (div_nonneg hz hp.le)
  have hpool : p * c + (d - p) * b = d * a := by
    dsimp [a, b, c]
    linarith only [mean_eq hp z, mean_eq hd z]
  have hh := add_le_add (mul_le_mul_of_nonneg_left (tangent hc ha) hp.le)
    (mul_le_mul_of_nonneg_left (tangent hb ha) (sub_nonneg.mpr hpd))
  unfold entropy
  rw [← mass_eq hd, ← mass_eq hp]
  change d * a * log a + (1 - d) * b * log b ≤ p * c * log c + (1 - p) * b * log b
  linarith only [hh, hpool, congrArg (fun r : ℝ => r * log a) hpool]

private lemma main_case (shape : AffineEntropyClaim) {p d z : ℝ}
    (hp : 0 < p) (hpd : p ≤ d) (hd1 : d ≤ 1) (hg : Guard p z) (hz1 : z ≤ 1) :
    0 < 1 - z + z / d ∧ 0 ≤ 1 - z ∧ 1 - z ≤ 2 ∧ entropy d z ≤ entropy p z := by
  have hd := hp.trans_le hpd
  refine ⟨?_, sub_nonneg.mpr hz1, ?_, ?_⟩
  · apply pos_of_mul_pos_right _ hd.le
    rw [mass_eq hd]
    rcases hg with hz | ⟨hp', hz⟩
    · exact add_pos_of_pos_of_nonneg hd (mul_nonneg (sub_nonneg.mpr hd1) hz)
    · linarith only [hp', hpd, mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr hd1)]
  · rcases hg with hz | ⟨_, hz⟩ <;> linarith only [hz]
  · rcases hg with hz | ⟨hp', hz⟩
    · exact antitone hz hz1 hp hpd hd1
    · exact (shape z hz hz1).1 (Set.mem_Ioi.mpr hp') (Set.mem_Ioi.mpr (hp'.trans_le hpd)) hpd

/-- For the signed tests, the two bases differ by at most one.
Jensen with weights d a and (1-d) b improves the price to log (5/4). -/
private lemma signed_case {d z : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hz : |z| < d) :
    0 < 1 - z + z / d ∧ 0 ≤ 1 - z ∧ 1 - z ≤ 2 ∧ entropy d z ≤ log (5 / 4) := by
  obtain ⟨hl, hu⟩ := abs_lt.mp hz
  have ha : 0 < 1 - z + z / d := by
    apply pos_of_mul_pos_right _ hd.le
    rw [mass_eq hd]
    linarith only [sq_pos_of_pos hd, mul_le_mul_of_nonneg_left hl.le (sub_nonneg.mpr hd1)]
  have hb : 0 < 1 - z := by linarith
  refine ⟨ha, hb.le, by linarith, ?_⟩
  have hj := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr ha) (Set.mem_Ioi.mpr hb)
    (mul_nonneg hd.le ha.le) (mul_nonneg (sub_nonneg.mpr hd1) hb.le) (mean_eq hd z)
  simp only [smul_eq_mul] at hj
  have hs : d * (1 - z + z / d) * (1 - z + z / d) + (1 - d) * (1 - z) * (1 - z) =
      1 + (1 - d) * z ^ 2 / d := by
    field_simp
    ring
  rw [hs, mass_eq hd] at hj
  have hvar : (1 - d) * z ^ 2 / d ≤ 1 / 4 := by
    apply (div_le_iff₀ hd).mpr
    linarith only [mul_le_mul_of_nonneg_left (sq_le_sq' hl.le hu.le) (sub_nonneg.mpr hd1),
      mul_nonneg hd.le (sq_nonneg (d - 1/2))]
  have hvar0 := div_nonneg (mul_nonneg (sub_nonneg.mpr hd1) (sq_nonneg z)) hd.le
  exact hj.trans (log_le_log (by linarith only [hvar0]) (by linarith only [hvar]))

/-- For each M and τ with M τ < δ, the threshold works simultaneously
for all densities ≥ 1/M, all admissible tilts and all higher prices. -/
private lemma uniform (shape : AffineEntropyClaim) (J M δ τ : ℝ) (hJ : 0 < J) (hM : 2 ≤ M)
    (hτ : M * τ < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ p z K d D : ℝ, 1/M ≤ p →
      ((Guard p z ∧ z ≤ 1 ∧ entropy p z ≤ K) ∨ (|z| < p ∧ log (5/4) ≤ K)) →
      p ≤ d → d ≤ 1 → 0 ≤ D → D ≤ 1 → n * |D-d| ≤ τ →
      let h := H J n
      (D*(1-z+z/d)^(1/h) + (1-D)*(1-z)^(1/h))^(h*n) ≤ exp (J*K+δ) := by
  have hM0 : 0 < M := by linarith
  let B := 2 * M / exp 2
  have hB : 0 < B := by dsimp [B]; positivity
  have hgap := sub_pos.mpr hτ
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop
    (J + B * J ^ 2 / (δ - M * τ))] with n hn
  have hsize : B * J ^ 2 / (δ - M * τ) ≤ n - J := by linarith only [hn]
  have hnJ : J < n := sub_pos.mp (lt_of_lt_of_le (by positivity) hsize)
  intro p z K d D hp ht hpd hd1 hD hD1 hclose
  have hp0 : 0 < p := (one_div_pos.mpr hM0).trans_le hp
  have hd := hp0.trans_le hpd
  have hdata : 0 < 1 - z + z / d ∧ 0 ≤ 1 - z ∧ 1 - z ≤ 2 ∧ entropy d z ≤ K := by
    rcases ht with ⟨hg, hz1, hk⟩ | ⟨hz, hk⟩
    · obtain ⟨ha, hb, hb2, he⟩ := main_case shape hp0 hpd hd1 hg hz1
      exact ⟨ha, hb, hb2, he.trans hk⟩
    · obtain ⟨ha, hb, hb2, he⟩ := signed_case hd hd1 (hz.trans_le hpd)
      exact ⟨ha, hb, hb2, he.trans hk⟩
  obtain ⟨ha, hb, hb2, he⟩ := hdata
  have haM : 1 - z + z / d ≤ M := by
    apply le_of_mul_le_mul_left _ hd
    linarith only [mean_eq hd z, mul_nonneg (sub_nonneg.mpr hd1) hb,
      (div_le_iff₀ hM0).mp (hp.trans hpd)]
  have hcost : d * ((1 - z + z / d) * log (1 - z + z / d)) +
      (1 - d) * ((1 - z) * log (1 - z)) ≤ K := by
    rw [← mul_assoc, ← mul_assoc (1 - d), mass_eq hd]
    exact he
  refine (two_point hJ hnJ hM0 ha.le haM hb (hb2.trans hM) hd.le hd1 hD hD1
    (mean_eq hd z) hcost).trans (exp_le_exp.mpr ?_)
  have hquad : B * J ^ 2 / (n - J) ≤ δ - M * τ := by
    apply (div_le_iff₀ (sub_pos.mpr hnJ)).mpr
    linarith only [(div_le_iff₀ hgap).mp hsize]
  have hweight : M * (n - J) * |D - d| ≤ M * τ := by
    linarith only [mul_le_mul_of_nonneg_left hclose hM0.le,
      mul_nonneg (mul_nonneg hM0.le hJ.le) (abs_nonneg (D - d))]
  change J * K + B * J ^ 2 / (n - J) + M * (n - J) * |D - d| ≤ J * K + δ
  linarith only [hquad, hweight]

end GeneralTilt

/-- Use the same tolerance δ/20 for all p. The threshold on n can
depend on p, so the strict density floor leaves room for the quadratic error. -/
theorem general_tilt (shape : AffineEntropyClaim) : GeneralTiltClaim := by
  intro J p z K δ hJ hp _ hδ ht
  let M := max 2 (1/p)
  have hp0 : 0 < p := by linarith
  have hM : 2 ≤ M := le_max_left _ _
  have hM0 : 0 < M := by linarith
  have hM20 : M < 20 :=
    max_lt (by norm_num) ((div_lt_iff₀ hp0).mpr (by linarith only [hp]))
  have hfloor : 1/M ≤ p := by
    apply (div_le_iff₀ hM0).mpr
    linarith only [(div_le_iff₀ hp0).mp (show 1/p ≤ M from le_max_right _ _)]
  have hτ : M * (δ/20) < δ := by linarith only [mul_lt_mul_of_pos_right hM20 hδ]
  refine ⟨δ/20, by positivity, ?_⟩
  filter_upwards [GeneralTilt.uniform shape J M δ (δ/20) hJ hM hτ] with n hn
  intro d D
  apply hn p z K d D hfloor
  rcases ht with ⟨hg, hz1, rfl⟩ | ⟨hz, rfl⟩
  · exact Or.inl ⟨hg, hz1, le_rfl⟩
  · exact Or.inr ⟨hz, log_le_log (by norm_num) (by norm_num)⟩

end Page
