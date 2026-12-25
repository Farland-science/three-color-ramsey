module

public import AffineGrades

@[expose] public section

/-! Uniform replacement of the exponential envelope by positive-part powers.
On the cube we spend ε per coordinate. Outside it one signed test alone
pays for the polynomial growth, including the factor `tiny`. -/

open Finset Real Filter
noncomputable section
namespace Page

private theorem envelope_scalar {ε u r : ℝ} {n : ℕ}
    (hε : 0 < ε) (hn : 500 + ε ≤ (n : ℝ))
    (hscale : 2 * (500 + ε) ^ 2 ≤ ε * n)
    (hu : |u| ≤ 500) (hr : |r - 1| ≤ ε / 1000) :
    exp u ≤ exp ε * (max 0 (1 + r * u / n)) ^ n := by
  have hn0 : 0 < (n : ℝ) := by linarith
  have hb : |u - ε| ≤ 500 + ε := by
    apply (abs_sub u ε).trans
    rw [abs_of_pos hε]
    exact add_le_add hu le_rfl
  have ht : |(u - ε) / (n : ℝ)| ≤ 1 := by
    rw [abs_div, abs_of_pos hn0, div_le_iff₀ hn0, one_mul]
    exact hb.trans hn
  -- The exponential remainder and the perturbation of the slope
  -- each cost at most half of ε in the numerator.
  have hrem : ((u - ε) / (n : ℝ)) ^ 2 ≤ ε / 2 / n := by
    have hs := sq_le_sq' (abs_le.mp hb).1 (abs_le.mp hb).2
    rw [div_pow]
    field_simp
    linarith only [hs, hscale]
  have hslope : (u - ε) / (n : ℝ) + ε / 2 / n ≤ r * u / n := by
    have hprod : |(r - 1) * u| ≤ ε / 1000 * 500 := by
      rw [abs_mul]
      exact mul_le_mul hr hu (abs_nonneg _) (by positivity)
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ hn0.le
    linarith only [(abs_le.mp hprod).1]
  have hbase : exp ((u - ε) / n) ≤ max 0 (1 + r * u / n) := by
    apply le_max_of_le_right
    linarith only [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le ht)).2, hrem, hslope]
  calc
    exp u = exp ε * exp ((u - ε) / n) ^ n := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add, mul_div_cancel₀ _ hn0.ne', add_sub_cancel]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (exp_nonneg _) hbase n) (exp_nonneg _)

variable {I : Type} [Fintype I]

private theorem envelope_nonneg (n : ℕ) (z r x : I → ℝ) : 0 ≤ tent n z r x :=
  Finset.prod_nonneg fun _ _ => pow_nonneg (le_max_left _ _) _

private theorem envelope_cube {δ ε : ℝ} {n : ℕ} (hcard : Fintype.card I ≤ 3)
    (hε : 0 < ε) (hδ : 3 * ε ≤ δ) (hn : 500 + ε ≤ (n : ℝ))
    (hscale : 2 * (500 + ε) ^ 2 ≤ ε * n)
    (z r x : I → ℝ) (hz : ∀ j, |z j| ≤ 1) (hr : ∀ j, |r j - 1| ≤ ε / 1000)
    (hx : ∀ j, |x j| ≤ 500) :
    exp (dot z x) ≤ exp δ * tent n z r x := by
  have hd : (Fintype.card I : ℝ) * ε ≤ δ := by
    have hc : (Fintype.card I : ℝ) ≤ 3 := by exact_mod_cast hcard
    exact (mul_le_mul_of_nonneg_right hc hε.le).trans hδ
  rw [dot, Real.exp_sum]
  calc
    _ ≤ ∏ j, exp ε * (max 0 (1 + z j * r j * x j / n)) ^ n := by
      apply Finset.prod_le_prod₀ (fun _ _ => exp_nonneg _)
      intro j _
      have hu : |z j * x j| ≤ 500 := by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_right (hz j) (abs_nonneg _)).trans
          (by simpa only [one_mul] using hx j)
      rw [mul_comm (z j) (r j), mul_assoc (r j)]
      exact envelope_scalar hε hn hscale hu (hr j)
    _ = exp (Fintype.card I * ε) * tent n z r x := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Real.exp_natCast_mul, tent]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hd) (envelope_nonneg _ _ _ _)

-- At the boundary, 112 powers buy 22000. Bernoulli on the ratio
-- to that boundary value buys a further factor of M/500.
private theorem envelope_group {M : ℝ} (hM : 500 ≤ M) :
    44 * M ≤ (1 + 19 / 100 * M / 1008) ^ 112 := by
  have hbase : (22000 : ℝ) ≤ (1103 / 1008 : ℝ) ^ 112 := by
    rw [show 112 = (14 : ℕ)*8 by decide,pow_mul]
    exact le_trans (by norm_num : (22000:ℝ) ≤ (3.5)^8)
      (pow_le_pow_left₀ (by norm_num) (by norm_num) 8)
  have hratio : M / 500 ≤ (1 + 19 / 100 * (M - 500) / 1103) ^ 112 := by
    have h := one_add_mul_le_pow (show -2 ≤ 19 / 100 * (M - 500) / 1103 by linarith) 112
    push_cast at h
    have aux (r : ℝ) (hr : 1 + 112*(19/100*(M-500)/1103) ≤ r) :
        M / 500 ≤ r := by linarith only [hM,hr]
    apply aux
    convert h using 1
  calc
    _ = 22000 * (M / 500) := by ring
    _ ≤ (1103 / 1008 : ℝ) ^ 112 * (1 + 19 / 100 * (M - 500) / 1103) ^ 112 :=
      mul_le_mul hbase hratio (by linarith) (by positivity)
    _ = _ := by rw [← mul_pow]; congr 1; ring

-- A real block length n/1008 avoids the rounding loss in an integer partition.
private theorem envelope_blocks {n : ℕ} (hn : 1008 ≤ (n : ℝ)) {M : ℝ} (hM : 500 ≤ M) :
    4 * M ^ 9 ≤ tiny * (1 + 19 / 100 * M / n) ^ n := by
  have hn0 : 0 < (n : ℝ) := by linarith
  have hM0 : 0 ≤ M := by linarith
  have hstep : 0 ≤ 19 / 100 * M / (n : ℝ) := by positivity
  have hblock : 1 + 19 / 100 * M / 1008 ≤ (1 + 19 / 100 * M / n) ^ ((n : ℝ) / 1008) := by
    calc
      _ = 1 + ((n : ℝ) / 1008) * (19 / 100 * M / n) := by field_simp
      _ ≤ _ := one_add_mul_self_le_rpow_one_add (by linarith only [hstep]) (by linarith only [hn])
  have hpow : 44 * M ≤ ((1 + 19 / 100 * M / n) ^ ((n : ℝ) / 1008)) ^ 112 :=
    (envelope_group hM).trans (pow_le_pow_left₀ (by positivity) hblock _)
  have hcoeff : (4 : ℝ) ≤ tiny * 44 ^ 9 := by norm_num [tiny]
  calc
    _ ≤ tiny * 44 ^ 9 * M ^ 9 := mul_le_mul_of_nonneg_right hcoeff (by positivity)
    _ = tiny * (44 * M) ^ 9 := by rw [mul_pow,mul_assoc]
    _ ≤ tiny * (((1 + 19 / 100 * M / n) ^ ((n : ℝ) / 1008)) ^ 112) ^ 9 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hpow _) (by norm_num [tiny])
    _ = _ := by
      rw [← pow_mul, ← Real.rpow_mul_natCast (by positivity),
        show ((n : ℝ) / 1008) * ↑(112 * 9 : ℕ) = n by norm_num, Real.rpow_natCast]

private theorem envelope_match {r x : ℝ} (hr : |r - 1| ≤ 1 / 20) :
    19 / 100 * |x| ≤ signTilt (if 0 ≤ x then true else false) * r * x := by
  have hr' : 19 / 20 ≤ r := by linarith only [(abs_le.mp hr).1]
  by_cases h : 0 ≤ x
  · rw [ite_eq_left h, abs_of_nonneg h]
    change 19 / 100 * x ≤ 20 / 100 * r * x
    linarith only [h, mul_le_mul_of_nonneg_right hr' h]
  · have hx := le_of_not_ge h
    rw [ite_eq_right h, abs_of_nonpos hx]
    change 19 / 100 * -x ≤ -20 / 100 * r * x
    linarith only [hx, mul_le_mul_of_nonpos_right hr' hx]

variable [DecidableEq I]

private theorem envelope_signed_le (n : ℕ) (r x : I → ℝ) (b : I → Bool) :
    tent n (fun j => signTilt (b j)) r x ≤
      ∑ a : I → Bool, tent n (fun j => signTilt (a j)) r x :=
  Finset.single_le_sum (f := fun a : I → Bool => tent n (fun j => signTilt (a j)) r x)
    (fun a _ => envelope_nonneg n (fun j => signTilt (a j)) r x) (Finset.mem_univ b)

-- Match every sign, including those at coordinates other than j.
-- This keeps all the remaining factors at least one.
private theorem envelope_tail (n : ℕ) (r x : I → ℝ)
    (hr : ∀ k, |r k - 1| ≤ 1 / 20) (j : I) :
    (1 + 19 / 100 * |x j| / (n : ℝ)) ^ n ≤
      ∑ a : I → Bool, tent n (fun k => signTilt (a k)) r x := by
  let b : I → Bool := fun k => if 0 ≤ x k then true else false
  have hp (k : I) : (1 + 19 / 100 * |x k| / (n : ℝ)) ^ n ≤
      (max 0 (1 + signTilt (b k) * r k * x k / n)) ^ n := by
    apply pow_le_pow_left₀ (by positivity)
    exact le_max_of_le_right (add_le_add le_rfl
      (div_le_div_of_nonneg_right (envelope_match (hr k)) (Nat.cast_nonneg n)))
  refine le_trans ?_ (envelope_signed_le n r x b)
  calc
    _ = ∏ k : I, if k = j then (1 + 19 / 100 * |x k| / (n : ℝ)) ^ n else 1 := by
      rw [Finset.prod_ite_eq', ite_eq_left (Finset.mem_univ j)]
    _ ≤ tent n (fun k => signTilt (b k)) r x := by
      unfold tent
      apply Finset.prod_le_prod₀
      · intro k _
        split <;> positivity
      · intro k _
        split
        · exact hp k
        · exact (one_le_pow₀ (le_add_of_nonneg_right (by positivity))).trans (hp k)

/-- One tolerance and one eventual bound work for all points, tests and colors. -/
theorem envelopes : AffineEnvelopeClaim := by
  intro I _ _ T hcard hT δ hδ
  let ε := δ / 3
  have hε : 0 < ε := by unfold ε; positivity
  have hbudget : 3 * ε ≤ δ := by unfold ε; linarith
  refine ⟨min (1 / 20) (ε / 1000), by positivity, ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_ge (max (1008 + ε) (2 * (500 + ε) ^ 2 / ε))
  refine Filter.eventually_atTop.mpr ⟨N, ?_⟩
  intro n hn r x hr c
  have hlarge := hN.trans (Nat.cast_le.mpr hn)
  have hnε := (le_max_left _ _).trans hlarge
  have hscale : 2 * (500 + ε) ^ 2 ≤ ε * n := by
    rw [mul_comm ε]
    exact (div_le_iff₀ hε).mp ((le_max_right _ _).trans hlarge)
  have htiny : 0 ≤ tiny := by norm_num [tiny]
  by_cases hx : ∀ j, |x j| ≤ 500
  · have hrε (j : I) := (hr j).trans (min_le_right _ _)
    have hcube := envelope_cube hcard hε hbudget (by linarith only [hnε]) hscale
    have weighted (d : ℝ) (hd : 0 ≤ d) (z : I → ℝ)
        (hlo : ∀ j, -(300 / 1000) ≤ z j) (hhi : ∀ j, z j ≤ 1) :
        d * exp (dot z x) ≤ exp δ * (d * tent n z r x) := by
      have hz (j : I) : |z j| ≤ 1 := abs_le.mpr ⟨by linarith only [hlo j], hhi j⟩
      rw [mul_left_comm (exp δ) d]
      exact mul_le_mul_of_nonneg_left (hcube z r x hz hrε hx) hd
    have hneg := hcube (fun _ => signTilt false) r x (fun _ => by norm_num [signTilt]) hrε hx
    have hdot : dot (fun _ => signTilt false) x = -(20 / 100) * ∑ j, x j := by
      rw [dot, ← Finset.mul_sum]
      norm_num [signTilt, neg_div]
    rw [hdot] at hneg
    apply (hT.cube x hx c).trans
    rw [mul_add (exp δ), mul_add (exp δ) (T.b c * _), mul_left_comm (exp δ) tiny]
    refine add_le_add (add_le_add ?_ ?_) ?_
    · exact weighted _ (hT.bpos c).le _ (hT.zpos c) (hT.zle c)
    · rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun a _ => weighted _ (hT.enn a) _ (hT.wlo a) (hT.whi a)
    · exact mul_le_mul_of_nonneg_left (hneg.trans (mul_le_mul_of_nonneg_left
        (envelope_signed_le n r x (fun _ => false)) (exp_nonneg δ))) htiny
  · obtain ⟨i, hi⟩ := not_forall.mp hx
    obtain ⟨j, _, hj⟩ := Finset.exists_max_image univ (fun k => |x k|) ⟨i, mem_univ i⟩
    have hM : 500 ≤ |x j| := (lt_of_not_ge hi).le.trans (hj i (mem_univ i))
    have hsign := envelope_tail n r x (fun k => (hr k).trans (min_le_left _ _)) j
    have hrest : 0 ≤ T.b c * tent n (T.z c) r x + ∑ a, T.e a * tent n (T.w a) r x :=
      add_nonneg (mul_nonneg (hT.bpos c).le (envelope_nonneg _ _ _ _))
        (Finset.sum_nonneg fun a _ => mul_nonneg (hT.enn a) (envelope_nonneg _ _ _ _))
    calc
      T.Q x ≤ 4 * |x j| ^ 9 := hT.growth _ hM x (fun k => hj k (mem_univ k))
      _ ≤ tiny * (1 + 19 / 100 * |x j| / (n : ℝ)) ^ n :=
        envelope_blocks (by linarith only [hnε, hε]) hM
      _ ≤ exp δ * (tiny * (1 + 19 / 100 * |x j| / (n : ℝ)) ^ n) :=
        le_mul_of_one_le_left (mul_nonneg htiny (by positivity)) (Real.one_le_exp_iff.mpr hδ.le)
      _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hsign htiny).trans
        (le_add_of_nonneg_left hrest)) (exp_nonneg δ)

end Page
