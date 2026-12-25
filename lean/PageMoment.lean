module

public import PageColumn

@[expose] public section

/-!
# Uniform normalization of the one-column test

For L = log (|Y| ν) and b = η/(4J), counting and the cut condition give
E exp(2b|L|) ≤ 4. Jensen bounds the base of the tariff by a product of
exponential moments with opposite parameters ±cb, where cb = (1-h)/h.
Using z ≤ exp(z-1) on both factors puts the symmetric increment in the
exponent. Its expectation is at most 4c² by convexity of the exponential.

* `Page.moment_bound` gives a finite bound independent of the law.
* `Page.moment` gives the eventual statement used for deviation.
-/

open Finset Real Profile Filter
noncomputable section
namespace Page
open scoped Classical

variable {V : Type} [Fintype V]

private def momentLog (ν : Law V) (Y : Finset V) (y : V) : ℝ :=
  Real.log ((Y.card : ℝ) * ν.w y)

/-- Truncating at successively doubled heights gives a summable cost.
The last height can depend on the law and the function. -/
private theorem moment_dyadic (ν : Law V) (F : V → ℝ) (hv : (univ : Finset V).Nonempty)
    (tail : ∀ t : ℝ, 1 ≤ t → mass ν (univ.filter fun i => t < F i) ≤ 1 / t^2) :
    ν.E F ≤ 3 := by
  have step (t : ℝ) (ht : 1 ≤ t) :
      ν.E (fun i => min (F i) (2 * t)) ≤ ν.E (fun i => min (F i) t) + t * (1 / t^2) := by
    have ht0 : 0 ≤ t := by linarith
    refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left (tail t ht) ht0) _)
    rw [Law.E, Law.E, mass, sum_filter, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : t < F i
    · rw [ite_eq_left hi, min_eq_right hi.le]
      have hi' := mul_le_mul_of_nonneg_left (min_le_right (F i) (2*t)) (ν.nonneg i)
      linarith only [hi']
    · rw [ite_eq_right hi, mul_zero, add_zero, min_eq_left (le_of_not_gt hi)]
      exact mul_le_mul_of_nonneg_left (min_le_left _ _) (ν.nonneg i)
  have cap (k : ℕ) : ν.E (fun i => min (F i) (2^k)) ≤ 3 - 2 / 2^k := by
    induction k with
    | zero =>
      have h := ν.mono (f := fun i => min (F i) 1) (g := fun _ => 1)
        (fun i => min_le_right _ _)
      norm_num [ν.const] at h ⊢
      exact h
    | succ k ih =>
      rw [pow_succ']
      refine (step _ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans ?_
      refine (add_le_add_left ih _).trans (le_of_eq ?_)
      have hpos : 0 < (2:ℝ)^k := by positivity
      field_simp
      ring
  obtain ⟨i, _, hi⟩ := univ.exists_max_image F hv
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (F i) (by norm_num : (1:ℝ) < 2)
  have heq : (fun j => min (F j) (2^k)) = F :=
    funext fun j => min_eq_left ((hi j (mem_univ _)).trans hk.le)
  have h := cap k
  rw [heq] at h
  exact h.trans (sub_le_self _ (by positivity))

/-- Large positive log weights must be on a small set by counting.
Apply the cut bound to that whole set, including when it is empty. -/
private theorem moment_upper (ν : Law V) (Y : Finset V) {J η b : ℝ}
    (hY : Y.Nonempty) (hs : Supported ν Y) (hc : Cut ν Y J η)
    (hJ : 0 < J) (hη : 0 < η) (hb : 0 < b) (he : 2 * b * J = η) :
    ν.E (fun i => Real.exp (b * momentLog ν Y i)) ≤ 3 := by
  have hN : 0 < (Y.card : ℝ) := by exact_mod_cast card_pos.mpr hY
  apply moment_dyadic ν _ (hY.mono (subset_univ _))
  intro t ht
  have ht0 : 0 < t := by linarith
  let S := univ.filter fun i => t < Real.exp (b * momentLog ν Y i)
  have large (i : V) (hi : i ∈ S) : 0 < ν.w i ∧
      Real.exp (Real.log t / b) / (Y.card : ℝ) ≤ ν.w i := by
    have hi' := (mem_filter.mp hi).2
    have hw : 0 < ν.w i := by
      by_contra! hw
      have hw0 := le_antisymm hw (ν.nonneg i)
      simp [momentLog, hw0] at hi'
      exact (not_lt.mpr ht) hi'
    refine ⟨hw, (div_le_iff₀ hN).mpr ?_⟩
    rw [mul_comm (ν.w i), ← Real.exp_log (mul_pos hN hw), Real.exp_le_exp, div_le_iff₀ hb,
      mul_comm _ b]
    exact (Real.log_le_iff_le_exp ht0).mpr hi'.le
  have hSY : S ⊆ Y := by
    intro i hi
    by_contra hn
    exact (large i hi).1.ne' (hs i hn)
  have count : (S.card : ℝ) / Y.card ≤ Real.exp (-(Real.log t / b)) := by
    have hsum : ∑ _i ∈ S, Real.exp (Real.log t / b) / (Y.card : ℝ) ≤ 1 := by
      rw [← ν.total]
      exact (sum_le_sum (fun i hi => (large i hi).2)).trans
        (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _ => ν.nonneg i))
    rw [sum_const, nsmul_eq_mul] at hsum
    rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]
    exact le_trans (le_of_eq (by ring)) hsum
  change mass ν S ≤ _
  refine (Real.rpow_le_rpow_iff (sum_nonneg fun i _ => ν.nonneg i)
    (by positivity) hJ).mp ?_
  refine (hc S hSY).trans ((Real.rpow_le_rpow (by positivity) count hη.le).trans ?_)
  rw [← Real.exp_mul, one_div, Real.inv_rpow (sq_nonneg t), Real.rpow_def_of_pos (pow_pos ht0 2),
    ← Real.exp_neg, Real.log_pow]
  apply le_of_eq
  congr 1
  rw [← he]
  push_cast
  field_simp

/-- On the negative side a single reciprocal moment suffices. A column of
zero weight contributes zero, even if it belongs to the column set. -/
private theorem moment_reciprocal (ν : Law V) (Y : Finset V)
    (hY : Y.Nonempty) (hs : Supported ν Y) :
    ν.E (fun i => Real.exp (-momentLog ν Y i)) ≤ 1 := by
  have hN : 0 < (Y.card : ℝ) := by exact_mod_cast card_pos.mpr hY
  rw [Law.E, ← sum_subset (subset_univ Y) (fun i _ hi => by rw [hs i hi, zero_mul])]
  calc
    _ ≤ ∑ _i ∈ Y, 1 / (Y.card : ℝ) := by
      apply sum_le_sum
      intro i _
      rcases (ν.nonneg i).eq_or_lt with hw | hw
      · rw [← hw, zero_mul]
        positivity
      · rw [momentLog, Real.exp_neg, Real.exp_log (mul_pos hN hw)]
        exact le_of_eq (by field_simp)
    _ = 1 := by rw [sum_const, nsmul_eq_mul]; field_simp

private theorem moment_absolute (ν : Law V) (Y : Finset V) {J η b : ℝ}
    (hY : Y.Nonempty) (hs : Supported ν Y) (hc : Cut ν Y J η)
    (hJ : 0 < J) (hη : 0 < η) (hb : 0 < b) (hb1 : b ≤ 1) (he : 2 * b * J = η) :
    ν.E (fun i => Real.exp (b * |momentLog ν Y i|)) ≤ 4 := by
  calc
    _ ≤ ν.E (fun i => Real.exp (b * momentLog ν Y i) + Real.exp (-momentLog ν Y i)) := by
      apply ν.mono
      intro i
      rcases abs_cases (momentLog ν Y i) with ⟨hi, _⟩ | ⟨hi, hn⟩
      · rw [hi]
        exact le_add_of_nonneg_right (Real.exp_pos _).le
      · rw [hi]
        exact (Real.exp_le_exp.mpr (mul_le_of_le_one_left (neg_nonneg.mpr hn.le) hb1)).trans
          (le_add_of_nonneg_left (Real.exp_pos _).le)
    _ ≤ 4 := by
      rw [ν.add]
      linarith only [moment_upper ν Y hY hs hc hJ hη hb he, moment_reciprocal ν Y hY hs]

/-- A linear bound for the exponential increment on the chord from 0 to x. -/
private theorem moment_chord {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) (x : ℝ) :
    Real.exp (c*x) - 1 ≤ c * (Real.exp x - 1) := by
  have h := convexOn_exp.2 (Set.mem_univ x) (Set.mem_univ (0:ℝ)) hc
    (sub_nonneg.mpr hc1) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero] at h
  linarith only [h]

/-- The symmetric increment is quadratic in the contraction factor.
For x ≥ 0 the product (exp(cx)−1)(1−exp(−cx)) is at most (exp(cx)−1)². -/
private theorem moment_symm_aux {c x : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) (hx : 0 ≤ x) :
    Real.exp (c*x) + Real.exp (-(c*x)) - 2 ≤ c^2 * Real.exp (2*x) := by
  have h : 0 ≤ Real.exp (c*x) - 1 := sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hc hx))
  have hinv : Real.exp (c*x) * Real.exp (-(c*x)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hle : Real.exp (c*x) - 1 ≤ c * Real.exp x :=
    (moment_chord hc hc1 x).trans (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) hc)
  calc
    _ = (Real.exp (c*x) - 1) * (1 - Real.exp (-(c*x))) := by linarith only [hinv]
    _ ≤ (Real.exp (c*x) - 1)^2 := by
      rw [sq]
      apply mul_le_mul_of_nonneg_left _ h
      linarith only [Real.add_one_le_exp (c*x), Real.add_one_le_exp (-(c*x))]
    _ ≤ (c * Real.exp x)^2 := pow_le_pow_left₀ h hle _
    _ = _ := by rw [two_mul, Real.exp_add, mul_pow, sq (Real.exp x)]

private theorem moment_symm {c b : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) (hb : 0 < b) (x : ℝ) :
    Real.exp (c * b * x) + Real.exp (-(c * b * x)) - 2 ≤
      c^2 * Real.exp (2 * b * |x|) := by
  have h := moment_symm_aux hc hc1 (mul_nonneg hb.le (abs_nonneg x))
  rw [mul_assoc c, mul_assoc (2:ℝ)]
  rcases abs_cases x with ⟨hx, _⟩ | ⟨hx, _⟩
  · rw [hx] at h ⊢
    exact h
  · rw [hx] at h ⊢
    rw [mul_neg, mul_neg, neg_neg, add_comm] at h
    simpa only [mul_neg] using h

/-- Expand the normalization as an independent average. Only the outer
index needs positive weight. Inside the average we split off zero weights. -/
private theorem moment_tweak (ν : Law V) (Y : Finset V) (hY : Y.Nonempty)
    {h : ℝ} (hh : 0 < h) (i : V) (hi : 0 < ν.w i) :
    tweak ν h i = ν.E (fun j =>
      Real.exp ((1-h) * (momentLog ν Y i - momentLog ν Y j))) := by
  have hN : 0 < (Y.card : ℝ) := by exact_mod_cast card_pos.mpr hY
  rw [tweak, norm, sum_mul, Law.E]
  refine sum_congr rfl fun j _ => ?_
  rcases (ν.nonneg j).eq_or_lt with hj | hj
  · rw [← hj, Real.zero_rpow hh.ne', zero_mul, zero_mul]
  · rw [momentLog, momentLog, Real.log_mul hN.ne' hi.ne', Real.log_mul hN.ne' hj.ne',
      Real.rpow_def_of_pos hj, Real.rpow_def_of_pos hi, ← Real.exp_add]
    conv_rhs => lhs; rw [← Real.exp_log hj]
    rw [← Real.exp_add]
    congr 1
    ring

private theorem moment_jensen (ν : Law V) (p : V → ℝ) {q : ℝ} (hq : 1 ≤ q) :
    (ν.E (fun j => Real.exp (p j))) ^ q ≤ ν.E (fun j => Real.exp (p j * q)) := by
  have hj := (convexOn_rpow hq).map_sum_le (t := univ) (w := ν.w)
    (p := fun j => Real.exp (p j)) (fun j _ => ν.nonneg j) ν.total
    (fun j _ => Set.mem_Ici.mpr (Real.exp_pos _).le)
  simpa only [Law.E, smul_eq_mul, Real.exp_mul] using hj

/-- Jensen moves the power inside the independent average. After
separation of the two indices the log weights have opposite signs. -/
private theorem moment_product (ν : Law V) (Y : Finset V) (hY : Y.Nonempty)
    {h u : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hu : (1-h)/h = u) :
    ν.E (fun i => (tweak ν h i) ^ (1/h)) ≤
      ν.E (fun i => Real.exp (u * momentLog ν Y i)) *
      ν.E (fun j => Real.exp (-(u * momentLog ν Y j))) := by
  have hq : 1 ≤ 1/h := (le_div_iff₀ hh).mpr (by simpa using hh1)
  rw [← ν.rightScale, Law.E, Law.E]
  apply sum_le_sum
  intro i _
  rcases (ν.nonneg i).eq_or_lt with hi | hi
  · rw [← hi, zero_mul, zero_mul]
  apply mul_le_mul_of_nonneg_left _ hi.le
  rw [moment_tweak ν Y hY hh i hi, ← ν.scale]
  refine (moment_jensen ν _ hq).trans (ν.mono ?_)
  intro j
  rw [← Real.exp_add, ← hu]
  exact le_of_eq (congrArg Real.exp (by ring))

private theorem moment_factor {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x*y ≤ Real.exp (x + y - 2) := by
  have h (z : ℝ) : z ≤ Real.exp (z - 1) := by
    simpa using Real.add_one_le_exp (z - 1)
  rw [show x + y - 2 = (x - 1) + (y - 1) by ring, Real.exp_add]
  exact mul_le_mul (h x) (h y) hy (hx.trans (h x))

/-- The exponent can be bounded before taking the last power. -/
private theorem moment_base (ν : Law V) (Y : Finset V) (hY : Y.Nonempty)
    {h c b : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hb : 0 < b) (hu : (1-h)/h = c*b)
    (henv : ν.E (fun i => Real.exp (2 * b * |momentLog ν Y i|)) ≤ 4) :
    ν.E (fun i => (tweak ν h i) ^ (1/h)) ≤ Real.exp (c^2 * 4) := by
  refine (moment_product ν Y hY hh hh1 hu).trans ?_
  refine (moment_factor (ν.ge_zero (fun _ => (Real.exp_pos _).le))
    (ν.ge_zero (fun _ => (Real.exp_pos _).le))).trans (Real.exp_le_exp.mpr ?_)
  have hsym := ν.mono fun i => moment_symm hc hc1 hb (momentLog ν Y i)
  rw [ν.sub, ν.add, ν.const, ν.scale] at hsym
  exact hsym.trans (mul_le_mul_of_nonneg_left henv (sq_nonneg c))

/-- Quantitative uniform tariff estimate. The lower bound on n and the
error in the exponent are both independent of the underlying finite type. -/
theorem moment_bound {J η : ℝ} (hη : 0 < η) (hηJ : η < J) {n : ℕ}
    (hn : 4 * J^2 / η ≤ (n:ℝ) - J) (ν : Law V) (Y : Finset V)
    (hY : Y.Nonempty) (hs : Supported ν Y) (hcut : Cut ν Y J η) :
    tariff ν (H J n) n (tweak ν (H J n)) ≤
      Real.exp (4 * (4 * J^2 / η)^2 / ((n:ℝ) - J)) := by
  have hJ : 0 < J := hη.trans hηJ
  let b := η / (4 * J)
  let A := 4 * J^2 / η
  let c := A / ((n:ℝ) - J)
  have hb : 0 < b := by unfold b; positivity
  have hA : 0 < A := by unfold A; positivity
  have hd : 0 < (n:ℝ) - J := hA.trans_le hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hc : 0 ≤ c := (div_pos hA hd).le
  have hc1 : c ≤ 1 := (div_le_one hd).mpr hn
  have he : 2 * (2 * b) * J = η := by
    unfold b
    field_simp
    norm_num
  have hb1 : 2 * b ≤ 1 := by
    apply le_of_mul_le_mul_right _ hJ
    linarith only [he, hηJ, hJ]
  have henv := moment_absolute ν Y hY hs hcut hJ hη (by positivity : 0 < 2 * b) hb1 he
  have hh : 0 < H J n := sub_pos.mpr ((div_lt_one hn0).mpr (sub_pos.mp hd))
  have hh1 : H J n ≤ 1 := sub_le_self _ (div_nonneg hJ.le hn0.le)
  have heq : H J n * n = n - J := by
    rw [H, sub_mul, one_mul, div_mul_cancel₀ _ hn0.ne']
  have hu : (1 - H J n) / H J n = c * b := by
    rw [div_eq_iff hh.ne', show c * b * H J n = c * b * (H J n * n) / n by
      field_simp, heq]
    unfold c A b H
    field_simp
    ring
  have ht : 0 ≤ ν.E (fun i => (tweak ν (H J n) i) ^ (1 / H J n)) := by
    apply ν.ge_zero
    intro i
    have hw := ν.nonneg i
    have hnorm : 0 ≤ norm ν (H J n) :=
      sum_nonneg fun j _ => Real.rpow_nonneg (ν.nonneg j) _
    unfold tweak
    positivity
  rw [tariff, heq]
  refine (Real.rpow_le_rpow ht (moment_base ν Y hY hh hh1 hc hc1 hb hu henv) hd.le).trans ?_
  rw [← Real.exp_mul]
  exact le_of_eq (congrArg Real.exp (by unfold c A; field_simp))

/-- The one-column normalization has arbitrarily small uniform slack. -/
theorem moment : MomentClaim := by
  intro J η δ hη hηJ hδ
  let A := 4 * J^2 / η
  have hp : 0 < Real.log (1 + δ) := Real.log_pos (by linarith)
  obtain ⟨N, hN⟩ := exists_nat_gt (J + max A (4 * A^2 / Real.log (1 + δ)))
  refine eventually_atTop.mpr ⟨N, ?_⟩
  intro n hn V _ _ ν Y hY hs hcut
  have hm : max A (4 * A^2 / Real.log (1 + δ)) < (n:ℝ) - J := by
    have hcast : (N:ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith only [hcast, hN]
  have hA : 0 < A := by
    have hJ := hη.trans hηJ
    unfold A
    positivity
  obtain ⟨h₁, h₂⟩ := max_lt_iff.mp hm
  refine (moment_bound hη hηJ h₁.le ν Y hY hs hcut).trans ?_
  rw [← Real.le_log_iff_exp_le (by linarith : 0 < 1 + δ), div_le_iff₀ (hA.trans h₁)]
  exact (div_le_iff₀ hp).mp h₂.le |>.trans_eq (mul_comm _ _)

end Page
