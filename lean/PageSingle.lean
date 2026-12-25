module

public import PageTerms

@[expose] public section

/-! A single active column with no buffer. Bernoulli's inequality at a
shifted point gives a global affine lower bound on a positive-part power. -/

open Finset Real Filter
noncomputable section
namespace Page
open scoped Classical

-- Tangent to the power at a positive base u. Clipping increases the
-- argument of this tangent, so the same bound holds even below the cutoff.
private theorem single_bernoulli (m : ℕ) {u : ℝ} (hu : 0 < u) (y : ℝ) :
    u^m * (1 - (m : ℝ) * (u - 1) + y) ≤
      (max 0 (1 + y / ((m + 1 : ℕ) : ℝ)))^(m + 1) := by
  let v := max 0 (1 + y / ((m + 1 : ℕ) : ℝ))
  have hn : 0 < ((m + 1 : ℕ) : ℝ) := by positivity
  have hv : 0 ≤ v := le_max_left _ _
  have hv' : ((m + 1 : ℕ) : ℝ) + y ≤ ((m + 1 : ℕ) : ℝ) * v := by
    have h := mul_le_mul_of_nonneg_left (le_max_right 0
      (1 + y / ((m + 1 : ℕ) : ℝ))) hn.le
    rwa [mul_add, mul_one, mul_div_cancel₀ _ hn.ne'] at h
  have hr : -1 ≤ v/u := (neg_nonpos.mpr zero_le_one).trans (div_nonneg hv hu.le)
  calc
    _ ≤ u^m * (((m + 1 : ℕ) : ℝ) * v - m * u) := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hu.le m)
      push_cast at hv' ⊢
      linarith only [hv']
    _ = u^(m + 1) * (1 + ((m + 1 : ℕ) : ℝ) * (v/u - 1)) := by
      rw [pow_succ, mul_assoc]
      congr 1
      push_cast
      field_simp
      ring
    _ ≤ u^(m + 1) * (v/u)^(m + 1) := mul_le_mul_of_nonneg_left
      (one_add_mul_sub_le_pow hr _) (pow_nonneg hu.le _)
    _ = v^(m + 1) := by rw [← mul_pow, mul_div_cancel₀ _ hu.ne']

-- Only the exponential at the contact point needs an error estimate.
private theorem single_remainder {m s ε : ℝ} (hm : 0 < m) (hs : |s| ≤ m)
    (hscale : s^2 ≤ ε*m) : m * (exp (s/m) - 1) ≤ s + ε := by
  have ht : |s/m| ≤ 1 := by
    rwa [abs_div, abs_of_pos hm, div_le_iff₀ hm, one_mul]
  have hsq : (s/m)^2 ≤ ε/m := by
    rw [div_pow]
    field_simp
    simpa only [mul_comm m] using hscale
  apply (le_div_iff₀' hm).mp
  rw [add_div]
  linarith only [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le ht)).2, hsq]

variable {p A t a a' z b L C : ℝ}

-- Match the slope first. Only the nonnegative power is multiplied by
-- the surplus in the coefficient, so the sign of the line is immaterial.
private theorem single_affine {u B : ℝ} (m : ℕ) (hu : 0 < u) (hz : 0 < z) (hL : 0 < L)
    (hI : z*C ≤ L * (1 - (m : ℝ) * (u-1))) (hD : L ≤ z * u^m * B) (x : ℝ) :
    C + L*x ≤ B * (max 0 (1 + z*x / ((m + 1 : ℕ) : ℝ)))^(m + 1) := by
  let v := max 0 (1 + z*x / ((m + 1 : ℕ) : ℝ))
  apply le_of_mul_le_mul_left _ (mul_pos hz (pow_pos hu m))
  calc
    _ = u^m * (z*C + L * (z*x)) := by ring
    _ ≤ u^m * (L * (1 - (m : ℝ) * (u-1)) + L * (z*x)) :=
      mul_le_mul_of_nonneg_left (add_le_add_left hI _) (pow_nonneg hu.le _)
    _ = L * (u^m * (1 - (m : ℝ) * (u-1) + z*x)) := by ring
    _ ≤ L * v^(m+1) := mul_le_mul_of_nonneg_left (single_bernoulli m hu (z*x)) hL.le
    _ ≤ z * u^m * B * v^(m+1) :=
      mul_le_mul_of_nonneg_right hD (pow_nonneg (le_max_left _ _) _)
    _ = z * u^m * (B * v^(m+1)) := mul_assoc _ _ _

-- With m = n-1 choose u = exp(s/m), where s is the log slope ratio
-- minus δ/2. The exponent shift makes room at the intercept, and u^m
-- is exact, leaving another δ/2 for the slope perturbation.
private theorem single_scalar (hz : 0 < z) (hb : 0 < b) (hL : 0 < L) (hC : 0 < C)
    (hc : C ≤ L/z * (1 - log (L/(b*z)))) (δ : ℝ) (hδ : 0 < δ) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ r x : ℝ, |r - 1| ≤ τ →
        C + L*x ≤ exp δ * (b * (max 0 (1 + z*r*x/n))^n) := by
  let s := log (L/(b*z)) - δ/2
  have he : exp (-δ/2) < 1 := exp_lt_one_iff.mpr (by linarith only [hδ])
  refine ⟨min (1 - exp (-δ/2)) (L*(δ/4)/(z*C)), lt_min (sub_pos.mpr he) (by positivity), ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_ge (max (|s| + 1) (s^2 / (δ/4)))
  refine eventually_atTop.mpr ⟨N+1, ?_⟩
  rintro (_|m) hn
  · omega
  intro r x hr
  have hlarge := hN.trans (Nat.cast_le.mpr (Nat.le_of_succ_le_succ hn))
  have hs : |s| + 1 ≤ (m : ℝ) := (le_max_left _ _).trans hlarge
  have hm : 0 < (m : ℝ) := by linarith only [abs_nonneg s, hs]
  have hscale : s^2 ≤ (δ/4)*m :=
    (div_le_iff₀' (by positivity : 0 < δ/4)).mp ((le_max_right _ _).trans hlarge)
  let u := exp (s/m)
  have hu : 0 < u := exp_pos _
  have hpow : u^m = exp s := by
    unfold u
    rw [← exp_natCast_mul, mul_div_cancel₀ _ hm.ne']
  have hrlo : exp (-δ/2) ≤ r := by
    linarith only [(abs_le.mp (hr.trans (min_le_left _ _))).1]
  have hrhi : (r - 1) * (z*C) ≤ L*(δ/4) :=
    (le_div_iff₀ (mul_pos hz hC)).mp (abs_le.mp (hr.trans (min_le_right _ _))).2
  rw [← mul_assoc (exp δ)]
  apply single_affine m hu (mul_pos hz ((exp_pos _).trans_le hrlo)) hL
  · have h₁ := mul_le_mul_of_nonneg_left hc hz.le
    rw [← mul_assoc, mul_div_cancel₀ _ hz.ne'] at h₁
    have h₂ := single_remainder hm (show |s| ≤ (m : ℝ) by linarith only [hs]) hscale
    change (m : ℝ) * (u - 1) ≤ log (L/(b*z)) - δ/2 + δ/4 at h₂
    linarith only [h₁, hrhi, mul_le_mul_of_nonneg_left h₂ hL.le]
  · rw [hpow]
    calc
      L = b*z * exp (-δ/2 + s + δ) := by
        rw [show -δ/2 + s + δ = log (L/(b*z)) by unfold s; ring,
          exp_log (by positivity), mul_div_cancel₀ _ (mul_pos hb hz).ne']
      _ = z * exp (-δ/2) * exp s * (exp δ * b) := by rw [exp_add, exp_add]; ring
      _ ≤ _ := by gcongr

private def single_test (p A t a a' z b L C : ℝ) : Test (Fin 1) where
  col := fun _ => 0
  t := fun _ => t
  p := fun _ => p
  A := fun _ => A
  a := ![t*A, a, a']
  b := ![1, b, b]
  z := fun c _ => ![1, z, z] c
  e := fun _ => 0
  w := fun _ _ => 0
  C := C
  Q := fun x => C + L*x 0

private theorem single_powers (hz : 0 < z) (hb : 0 < b) (hL : 0 < L) (hC : 0 < C)
    (h₁ : C ≤ L * (1 - log L)) (h₂ : C ≤ L/z * (1 - log (L/(b*z)))) :
    Powers (single_test p A t a a' z b L C) 0 0 := by
  intro δ hδ
  obtain ⟨τ, hτ, hmain⟩ := single_scalar (z := 1) (b := 1) zero_lt_one zero_lt_one
    hL hC (by simpa using h₁) δ hδ
  obtain ⟨σ, hσ, hother⟩ := single_scalar hz hb hL hC h₂ δ hδ
  refine ⟨min τ σ, lt_min hτ hσ, ?_⟩
  filter_upwards [hmain, hother] with n hm ho r x hr c
  simp only [single_test, tent, zero_mul, sum_const_zero, add_zero, Fin.prod_univ_one]
  fin_cases c
  · exact hm (r 0) (x 0) ((hr 0).trans (min_le_left _ _))
  · exact ho (r 0) (x 0) ((hr 0).trans (min_le_right _ _))
  · exact ho (r 0) (x 0) ((hr 0).trans (min_le_right _ _))

private theorem single_bill :
    let T := single_test p A t a a' z b L C
    bill T.a T.b T.t T.p T.z =
      exp (-t*(A + log p)) + b*(exp (-a) + exp (-a'))*exp (t*entropy p z) := by
  have hfull : entropy p 1 = -log p := by
    unfold entropy
    rw [sub_self, zero_add, one_div, log_inv]
    ring
  intro T
  rw [bill, Fin.sum_univ_three]
  simp only [cost, Fin.sum_univ_one]
  change 1*exp (-(t*A)+t*entropy p 1) + b*exp (-a+t*entropy p z) +
      b*exp (-a'+t*entropy p z) = _
  rw [hfull, show -(t*A) + t*(-log p) = -t*(A + log p) by ring,
    exp_add (-a), exp_add (-a')]
  ring

private theorem single_permit (hp : 1/20 < p) (hp' : p < 1) (hA : 0 < A)
    (ht : 0 < t) (ha : 0 < a) (ha' : 0 < a') (hz : 0 < z) (hz' : z ≤ 1)
    (hb : 0 < b) (hL : 0 < L) (hC : 0 < C)
    (h₁ : C ≤ L * (1 - log L)) (h₂ : C ≤ L/z * (1 - log (L/(b*z))))
    (h₃ : exp (-t*(A + log p)) + b*(exp (-a) + exp (-a'))*exp (t*entropy p z) < C) :
    Permit (single_test p A t a a' z b L C) 0 0 (t+1) := by
  refine {
    inj := fun _ _ _ => Subsingleton.elim _ _
    ip := hC
    bpos := ?_
    enn := fun _ => le_rfl
    zguard := ?_
    wguard := fun _ _ => Or.inl le_rfl
    zle := ?_
    whi := fun _ _ => zero_le_one
    gram := ?_
    tpos := fun _ => ht
    total := ?_
    pmin := fun _ => hp
    pmax := fun _ => hp'
    apos := ?_
    matchPrice := fun _ => rfl
    matchTilt := fun _ => rfl
    buffer := le_rfl
    amplitude := le_rfl
    span := fun _ => lt_trans (by norm_num) hp
    norm := zero_lt_one
    approximation := single_powers hz hb hL hC h₁ h₂
    price := ?_ }
  · intro c
    fin_cases c
    · exact zero_lt_one
    · exact hb
    · exact hb
  · intro c _
    apply Or.inl
    fin_cases c
    · exact zero_le_one
    · exact hz.le
    · exact hz.le
  · intro c _
    fin_cases c
    · exact le_rfl
    · exact hz'
    · exact hz'
  · change Positive (Fin 1) (fun x => C + L*x 0 - C)
    simp only [add_sub_cancel_left]
    exact Positive.mul (.const L hL.le) (.coord 0)
  · rw [Fin.sum_univ_one]
    exact lt_add_one t
  · intro c
    fin_cases c
    · exact mul_pos ht hA
    · exact ha
    · exact ha'
  · rw [single_bill]
    simpa only [single_test, zero_mul, sum_const_zero, add_zero] using h₃

/-- Specialize the common comparison to one active column. The weight
has no fixed upper bound and both scalar tangent conditions may be tight. -/
theorem one (base : Common) : OneClaim := by
  intro p A t a a' z b L C hp hp' hA ht ha ha' hz hz' hb hL hC h₁ h₂ h₃
  let T := single_test p A t a a' z b L C
  obtain ⟨ρ, hρ, K, hK⟩ := base T 0 0 (t+1)
    (single_permit hp hp' hA ht ha ha' hz hz' hb hL hC h₁ h₂ h₃)
  refine ⟨ρ, hρ, K, ?_⟩
  intro V _ _ χ X Y i j k offset sym hx hy h₀ h₁ h₂ hs hd
  have hg : Allowed T χ (fun _ => offset) ![i,j,k] X (fun _ => Y) := by
    refine ⟨hx, fun _ => hy, ?_, fun _ => h₀, fun _ => hs⟩
    intro c
    fin_cases c
    · exact fun B hB hmono => h₀ B (hB.trans subset_union_left) hmono
    · exact h₁
    · exact h₂
  have hu := hK V χ _ _ _ _ sym hg (fun _ => hd)
  rw [charge, dot, Fin.sum_univ_three, Fin.sum_univ_one, Fin.sum_univ_one] at hu
  change size X + t*size Y ≤ t*A*i + a*j + a'*k + t*offset + K at hu
  linarith only [hu]

end Page
