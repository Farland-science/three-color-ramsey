module

public import PageTerms

@[expose] public section

/-! The paired test for a level-two shape. A single sign choice pays the
buffer on the cube and the entire polynomial outside it. -/
open Finset Real Filter
noncomputable section
namespace Page.Twin

-- From 484 blocks of length ⌊n/484⌋, allocate 44 to each of the eleven
-- degrees. In each group, two blocks give linear growth and 42 pay the cost.
private theorem tail_blocks {n : ℕ} (hn : 16000 ≤ n) {M : ℝ} (hM : 512 ≤ M) :
    100 * M ^ 11 ≤ 1 / 10 ^ 11 * (1 + M / 4 / n) ^ n := by
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM0 : 0 ≤ M := by linarith
  have hsize : (n : ℝ) ≤ 500 * ((n / 484 : ℕ) : ℝ) := by
    exact_mod_cast (show n ≤ 500 * (n / 484) by omega)
  have hstep : 0 ≤ M / 4 / (n : ℝ) := by positivity
  have hblock : 1 + M / 2000 ≤ (1 + M / 4 / (n : ℝ)) ^ (n / 484) := by
    refine le_trans (add_le_add le_rfl ?_)
      (one_add_mul_le_pow (by linarith only [hstep] : -2 ≤ M / 4 / (n : ℝ)) (n / 484))
    rw [← mul_div_assoc, le_div_iff₀ hn0]
    linarith only [mul_le_mul_of_nonneg_left hsize hM0]
  have hgroup : 20 * M ≤ (1 + M / 2000) ^ 44 := by
    have hfixed : 10000 ≤ (1 + M / 2000) ^ 42 := by
      calc
        (10000 : ℝ) ≤ (5 / 4) ^ 42 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith only [hM]) _
    have hlinear : M / 500 ≤ (1 + M / 2000) ^ 2 := by
      linarith only [sq_nonneg (1 - M / 2000)]
    rw [show 44 = 42 + 2 from rfl, pow_add]
    convert mul_le_mul hfixed hlinear (by positivity) (by positivity) using 1
    ring
  calc
    _ ≤ 1 / 10 ^ 11 * (20 * M) ^ 11 := by
      rw [mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ ≤ 1 / 10 ^ 11 * ((1 + M / 2000) ^ 44) ^ 11 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hgroup _) (by positivity)
    _ ≤ 1 / 10 ^ 11 * ((1 + M / 4 / (n : ℝ)) ^ (n / 484)) ^ 484 := by
      rw [← pow_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hblock _) (by positivity)
    _ ≤ _ := by
      rw [← pow_mul]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (le_add_of_nonneg_right hstep) (Nat.div_mul_le_self n 484))
        (by positivity)

-- The scalar estimate adapts the exponential remainder argument of ThreeEnvelope.
private theorem cube_scalar {ε u r : ℝ} {n : ℕ}
    (hε : 0 < ε) (hn : 512 + ε ≤ (n : ℝ))
    (hscale : 2 * (512 + ε) ^ 2 ≤ ε * n)
    (hu : |u| ≤ 512) (hr : |r - 1| ≤ ε / 1024) :
    exp u ≤ exp ε * (max 0 (1 + r * u / n)) ^ n := by
  have hn0 : 0 < (n : ℝ) := by linarith
  have hb : |u - ε| ≤ 512 + ε := by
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
    have hprod : |(r - 1) * u| ≤ ε / 1024 * 512 := by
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

private theorem cube_bound {ε : ℝ} {n : ℕ}
    (hε : 0 < ε) (hn : 512 + ε ≤ (n : ℝ))
    (hscale : 2 * (512 + ε) ^ 2 ≤ ε * n)
    (z r x : Fin 2 → ℝ) (hz : ∀ j, |z j| ≤ 1)
    (hr : ∀ j, |r j - 1| ≤ ε / 1024) (hx : ∀ j, |x j| ≤ 512) :
    exp (dot z x) ≤ exp (ε + ε) * tent n z r x := by
  have h (j : Fin 2) : exp (z j * x j) ≤
      exp ε * (max 0 (1 + z j * r j * x j / n)) ^ n := by
    have hu : |z j * x j| ≤ 512 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (hz j) (abs_nonneg _)).trans
        (by simpa only [one_mul] using hx j)
    rw [mul_comm (z j) (r j), mul_assoc (r j)]
    exact cube_scalar hε hn hscale hu (hr j)
  rw [dot, Fin.sum_univ_two, exp_add, exp_add, tent, Fin.prod_univ_two,
    mul_mul_mul_comm (exp ε) (exp ε)]
  exact mul_le_mul (h 0) (h 1) (exp_nonneg _) (by positivity)

private def signs (x : Fin 2 → ℝ) (j : Fin 2) : Bool := decide (0 ≤ x j)

private theorem signed_bound (b : Bool) : |signed 0.268 b| ≤ 1 := by
  cases b <;> norm_num [signed]

private theorem signs_eq (x : Fin 2 → ℝ) (j : Fin 2) :
    signed 0.268 (signs x j) * x j = 0.268 * |x j| := by
  simp only [signed, signs, decide_eq_true_eq]
  split
  · next h => rw [abs_of_nonneg h]
  · next h => rw [abs_of_nonpos (le_of_not_ge h), neg_mul, mul_neg]

private theorem tent_nonneg (n : ℕ) (z r x : Fin 2 → ℝ) : 0 ≤ tent n z r x :=
  Finset.prod_nonneg fun _ _ => pow_nonneg (le_max_left _ _) _

private theorem signs_le (n : ℕ) (r x : Fin 2 → ℝ) :
    tent n (fun j => signed 0.268 (signs x j)) r x ≤
      ∑ b : Fin 2 → Bool, tent n (fun j => signed 0.268 (b j)) r x :=
  Finset.single_le_sum
    (f := fun b : Fin 2 → Bool => tent n (fun j => signed 0.268 (b j)) r x)
    (fun _ _ => tent_nonneg _ _ _ _) (mem_univ (signs x))

-- Using the sum of magnitudes as M lets both factors contribute, even
-- when the coordinates have opposite signs.
private theorem tail_signed (n : ℕ) (r x : Fin 2 → ℝ)
    (hr : ∀ j, |r j - 1| ≤ 1 / 20) :
    (1 + (|x 0| + |x 1|) / 4 / n) ^ n ≤
      ∑ b : Fin 2 → Bool, tent n (fun j => signed 0.268 (b j)) r x := by
  have h (j : Fin 2) : 1 + |x j| / 4 / n ≤
      max 0 (1 + signed 0.268 (signs x j) * r j * x j / n) := by
    apply le_max_of_le_right
    apply add_le_add le_rfl
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [mul_right_comm, signs_eq]
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp (hr j)).1 (abs_nonneg (x j)),
      abs_nonneg (x j)]
  refine le_trans ?_ (signs_le n r x)
  rw [tent, Fin.prod_univ_two, ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  refine le_trans ?_ (mul_le_mul (h 0) (h 1) (by positivity) (le_max_left _ _))
  rw [add_div, add_div, add_mul, one_mul, mul_add, mul_one]
  linarith only [show 0 ≤ |x 0| / 4 / (n : ℝ) * (|x 1| / 4 / n) by positivity]

private theorem powers (T : Test (Fin 2))
    (hb : ∀ c, 0 < T.b c) (hz : ∀ c j, 0 < T.z c j ∧ T.z c j ≤ 1)
    (he : ∀ a, T.e a = 0)
    (hc : ∀ x : Fin 2 → ℝ, (∀ j, |x j| ≤ 512) → ∀ c,
      T.Q x ≤ T.b c * exp (dot (T.z c) x) + buffer (x 0) (x 1))
    (hg : ∀ (M : ℝ) (x : Fin 2 → ℝ), 512 ≤ M → |x 0| ≤ M → |x 1| ≤ M →
      T.Q x ≤ 100 * M ^ 11) :
    Powers T (1 / 10 ^ 11) 0.268 := by
  intro δ hδ
  let ε := δ / 2
  have hε : 0 < ε := by unfold ε; positivity
  refine ⟨min (1 / 20) (ε / 1024), by positivity, ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_ge (max (512 + ε) (2 * (512 + ε) ^ 2 / ε))
  refine eventually_atTop.mpr ⟨max N 16000, ?_⟩
  intro n hn r x hr c
  simp only [he, zero_mul, sum_const_zero, add_zero]
  have hbuf : 0 ≤ (1 : ℝ) / 10 ^ 11 := by positivity
  by_cases hx : ∀ j, |x j| ≤ 512
  · have hlarge := hN.trans (Nat.cast_le.mpr (le_trans (le_max_left _ _) hn))
    have hnε := (le_max_left _ _).trans hlarge
    have hscale : 2 * (512 + ε) ^ 2 ≤ ε * n := by
      rw [mul_comm ε]
      exact (div_le_iff₀ hε).mp ((le_max_right _ _).trans hlarge)
    have hrε (j : Fin 2) := (hr j).trans (min_le_right _ _)
    have main := cube_bound hε hnε hscale (T.z c) r x
      (fun j => by rw [abs_of_pos (hz c j).1]; exact (hz c j).2) hrε hx
    have extra := cube_bound hε hnε hscale (fun j => signed 0.268 (signs x j)) r x
      (fun j => signed_bound (signs x j)) hrε hx
    rw [dot, Fin.sum_univ_two, signs_eq, signs_eq, ← mul_add] at extra
    apply (hc x hx c).trans
    rw [buffer, show δ = ε + ε by unfold ε; ring, mul_add (exp _),
      mul_left_comm (exp _) (T.b c), mul_left_comm (exp _) (1 / 10 ^ 11)]
    exact add_le_add (mul_le_mul_of_nonneg_left main (hb c).le)
      (mul_le_mul_of_nonneg_left (extra.trans (mul_le_mul_of_nonneg_left
        (signs_le n r x) (exp_nonneg _))) hbuf)
  · let M := |x 0| + |x 1|
    have h₀ : |x 0| ≤ M := le_add_of_nonneg_right (abs_nonneg _)
    have h₁ : |x 1| ≤ M := le_add_of_nonneg_left (abs_nonneg _)
    have hM : 512 ≤ M := by
      by_contra! hm
      apply hx
      intro j
      fin_cases j
      · exact h₀.trans hm.le
      · exact h₁.trans hm.le
    have hs := tail_signed n r x (fun j => (hr j).trans (min_le_left _ _))
    calc
      T.Q x ≤ 100 * M ^ 11 := hg M x hM h₀ h₁
      _ ≤ 1 / 10 ^ 11 * (1 + M / 4 / n) ^ n :=
        tail_blocks ((le_max_right _ _).trans hn) hM
      _ ≤ exp δ * (1 / 10 ^ 11 * (1 + M / 4 / n) ^ n) :=
        le_mul_of_one_le_left (by unfold M; positivity) (Real.one_le_exp_iff.mpr hδ.le)
      _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hs hbuf).trans
        (le_add_of_nonneg_left (mul_nonneg (hb c).le (tent_nonneg _ _ _ _)))) (exp_nonneg _)

private theorem paired_cube {P : Polynomial} (S : Shape P) (u v t t' x x' a : ℝ) :
    let T := paired P u v t t' x x' a
    ∀ y : Fin 2 → ℝ, (∀ j, |y j| ≤ 512) → ∀ c,
      T.Q y ≤ T.b c * exp (dot (T.z c) y) + buffer (y 0) (y 1) := by
  intro T y hy c
  rw [dot, Fin.sum_univ_two]
  fin_cases c
  · change _ ≤ 1 * exp (1 * y 0 + P.tilt * y 1) + _
    rw [one_mul, one_mul]
    exact S.active _ _ (hy 0) (hy 1)
  · change _ ≤ 1 * exp (P.tilt * y 0 + 1 * y 1) + _
    rw [one_mul, one_mul, add_comm (P.tilt * y 0)]
    exact S.second _ _ (hy 0) (hy 1)
  · change _ ≤ P.g * exp (P.beta * y 0 + P.beta * y 1) + _
    rw [← mul_add]
    exact S.inactive _ _ (hy 0) (hy 1)

private theorem unit_entropy (p : ℝ) : entropy p 1 = -log p := by
  unfold entropy
  rw [sub_self, zero_add, one_div, Real.log_inv]
  ring

-- At each of the two active colors the corresponding tilt is one.
private theorem paired_bill (P : Polynomial) (u v t t' x x' a : ℝ) :
    let T := paired P u v t t' x x' a
    bill T.a T.b T.t T.p T.z = charge P u v t t' x x' a := by
  intro T
  rw [bill, Fin.sum_univ_three]
  simp only [cost, Fin.sum_univ_two]
  change 1 * exp (-(t*x) + (t*entropy u 1 + t'*entropy v P.tilt)) +
    1 * exp (-(t'*x') + (t*entropy u P.tilt + t'*entropy v 1)) +
    P.g * exp (-a + (t*entropy u P.beta + t'*entropy v P.beta)) = _
  rw [one_mul, one_mul, unit_entropy, unit_entropy, charge]
  apply congrArg₂ (· + ·)
  · apply congrArg₂ (· + ·) <;> apply congrArg Real.exp <;> ring
  · apply congrArg (P.g * ·)
    apply congrArg Real.exp
    ring

private theorem sign_fee :
    1 / 10 ^ 11 * (2 : ℝ) ^ Fintype.card (Fin 2) * exp (8 * log 2) = 4 * 2 ^ 8 / 10 ^ 11 := by
  have h : exp (8 * log 2) = 2 ^ 8 := by
    rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul,
      Real.exp_log (by norm_num)]
  rw [h, Fintype.card_fin]
  norm_num

/-- Each certified two-column shape gives the requested comparison. -/
theorem twin (base : Page.Common) : TwinClaim := by
  intro P S u v t t' x x' a hu hu' hv hv' ht ht' htotal hx hx' ha hp
  let T := paired P u v t t' x x' a
  have hb : ∀ c, 0 < T.b c := by
    intro c
    fin_cases c
    · exact zero_lt_one
    · exact zero_lt_one
    · exact S.gp
  have hz : ∀ c j, 0 < T.z c j ∧ T.z c j ≤ 1 := by
    intro c j
    fin_cases c <;> fin_cases j
    · exact ⟨zero_lt_one, le_rfl⟩
    · exact ⟨S.tp, S.tu⟩
    · exact ⟨S.tp, S.tu⟩
    · exact ⟨zero_lt_one, le_rfl⟩
    · exact ⟨S.bp, S.bu⟩
    · exact ⟨S.bp, S.bu⟩
  have he : ∀ k, T.e k = 0 := fun _ => rfl
  have hd : ∀ j, 0.27 < T.p j := by
    intro j
    fin_cases j
    · exact hu
    · exact hv
  apply base T (1 / 10 ^ 11) 0.268 8
  refine {
    inj := Fin.castSucc_injective _
    ip := S.positive
    bpos := hb
    enn := fun _ => le_rfl
    zguard := fun c j => Or.inl (hz c j).1.le
    wguard := fun _ _ => Or.inl le_rfl
    zle := fun c j => (hz c j).2
    whi := fun _ _ => zero_le_one
    gram := S.formal
    tpos := ?_
    total := ?_
    pmin := fun j => lt_trans (by norm_num) (hd j)
    pmax := ?_
    apos := ?_
    matchPrice := ?_
    matchTilt := ?_
    buffer := by positivity
    amplitude := by norm_num
    span := fun j => lt_trans (by norm_num) (hd j)
    norm := by norm_num
    approximation := powers T hb hz he (paired_cube S u v t t' x x' a)
      (fun M y => S.growth M (y 0) (y 1))
    price := ?_ }
  · intro j
    fin_cases j
    · exact ht
    · exact ht'
  · rw [Fin.sum_univ_two]
    exact htotal
  · intro j
    fin_cases j
    · exact hu'
    · exact hv'
  · intro c
    fin_cases c
    · exact mul_pos ht hx
    · exact mul_pos ht' hx'
    · exact ha
  · intro j; fin_cases j <;> rfl
  · intro j; fin_cases j <;> rfl
  · simp only [he, zero_mul, sum_const_zero, add_zero, sign_fee]
    exact (congrArg (· + 4 * 2 ^ 8 / 10 ^ 11)
      (paired_bill P u v t t' x x' a)).le.trans_lt hp

end Page.Twin
