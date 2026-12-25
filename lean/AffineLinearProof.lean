module

public import AffineLinear

@[expose] public section

/-! Soundness of the affine one-column comparison, including empty regions. -/

open Real Finset Page.Checked Page.Cells

namespace Page.Affine

-- Neither a sign for c nor strict positivity of a rounded exponential is
-- an input. The strict product comparison forces all three factors positive.
private theorem l5_inverse {a b : ℤ} {c : Fr} (h : inversePair a b c = true) :
    Real.exp (-(scalar a).val) + Real.exp (-(scalar b).val) < c.val := by
  have hsum := (smaller_iff _ _).mp h
  rw [Fr.val_add, Fr.val_mul, Fr.val_mul, mul_assoc] at hsum
  have hprod := (add_nonneg (under_nn _) (under_nn _)).trans_lt hsum
  have hc := pos_of_mul_pos_left hprod (mul_nonneg (under_nn _) (under_nn _))
  have hxy := pos_of_mul_pos_right hprod hc.le
  have hx := pos_of_mul_pos_left hxy (under_nn _)
  have hy := pos_of_mul_pos_right hxy (under_nn _)
  rw [Real.exp_neg, Real.exp_neg, ← one_div, ← one_div]
  refine lt_of_le_of_lt (add_le_add (one_div_le_one_div_of_le hx (under_le _))
    (one_div_le_one_div_of_le hy (under_le _))) ?_
  rw [one_div_add_one_div hx.ne' hy.ne', div_lt_iff₀ hxy]
  exact hsum

private theorem l5_scale (n : ℕ) :
    (scalar ((n : ℤ) * 10^6)).val = val n := by
  rw [scalar_val, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat, val]
  ring

private theorem l5_threshold {s : Data} {i p : ℕ} {d : Rates}
    (hd : Region (realBook s i) d) (h : limits s i p = true) :
    (fraction p).val < d 0 := by
  have hcap := l5_inverse h
  rw [l5_scale, l5_scale, Fr.val_sub, one_val] at hcap
  change Real.exp (-realBook s i 1) + Real.exp (-realBook s i 2) < 1 - (fraction p).val at hcap
  have hsum := hd.2.1
  rw [Fin.sum_univ_three] at hsum
  linarith only [hsum, hd.2.2 1, hd.2.2 2, hcap]

private theorem l5_empty {s : Data} {i p : ℕ} {d : Rates}
    (hd : Region (realBook s i) d) (h : emptyTest s i p = true) : False := by
  simp only [emptyTest, Bool.and_eq_true] at h
  obtain ⟨hlim, hu⟩ := h
  have hb := exp_upper hu
  rw [neg_mul, scalar_val, Int.cast_neg, neg_div, ← scalar_val, l5_scale] at hb
  exact (not_lt_of_ge (hd.2.2 0)) (hb.trans (l5_threshold hd hlim))

private theorem l5_fraction (n : ℕ) : (fraction n).val = (n : ℝ) / 10^20 := by
  rw [fraction, scalar_val, Int.cast_natCast]

private theorem l5_range {n : ℕ} (h : 10^20 < 20*n) (h' : n < 10^20) :
    1/20 < (fraction n).val ∧ (fraction n).val < 1 := by
  rw [l5_fraction]
  constructor
  · rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm (n : ℝ)]
    exact_mod_cast h
  · rw [div_lt_iff₀ (by positivity), one_mul]
    exact_mod_cast h'

private theorem l5_pct_range {n : ℕ} (h : 0 < n) (h' : n < unit) :
    0 < (pct n).val ∧ (pct n).val < 1 := by
  rw [pct, Fr.val_frac, Int.cast_natCast]
  refine ⟨div_pos (Nat.cast_pos.mpr h) (by positivity), ?_⟩
  rw [div_lt_iff₀ (by positivity), one_mul]
  unfold unit at h'
  exact_mod_cast h'

private theorem l5_t (r : Raw 1) :
    (amount (r.comb 0).mass).val = r.t 0 := by
  rw [amount, Fr.val_frac, Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat, Raw.t]

private theorem l5_a (r : Raw 1) (c : Col) :
    (money (r.price c)).val = r.a c := by
  rw [money, Fr.val_frac, Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat, Raw.a]

-- The raw active check uses a directly, while the column slope is a/t.
private theorem l5_active {a t p y z lp lm : ℝ} (ht : 0 < t) (hz : 0 < z)
    (hp : lp < Real.log p) (hm : lm < Real.log (1-y))
    (h : -lm*z + y*(1-z) < (a + t*lp)*z) :
    -Real.log (1-y) + y*(1-z)/z < t*(a/t + Real.log p) := by
  calc
    _ ≤ -lm + y*(1-z)/z := add_le_add (neg_le_neg hm.le) le_rfl
    _ = (-lm*z + y*(1-z))/z := by rw [add_div, mul_div_cancel_right₀ _ hz.ne']
    _ < a + t*lp := (div_lt_iff₀ hz).mpr h
    _ ≤ a + t*Real.log p := add_le_add le_rfl (mul_le_mul_of_nonneg_left hp.le ht.le)
    _ = _ := by rw [mul_add, mul_div_cancel₀ _ ht.ne']

-- Increasing either inactive price decreases its contribution. The
-- divergence is subtracted with a positive coefficient, so use its ceiling.
private theorem l5_inactive {a b t p y z : ℝ} {e₁ e₂ f : ℤ} {ly D : ℝ}
    (ht : 0 < t) (hy : ly < Real.log y) (hd : entropy p z ≤ D)
    (ha : (scalar e₁).val ≤ a) (hb : (scalar e₂).val ≤ b)
    (hf : (scalar f).val ≤ ly + (1-y)*(1-z) - t*D)
    (hi : inversePair e₁ e₂ (under f) = true) :
    Real.exp (-a) + Real.exp (-b) ≤ Real.exp (Real.log y + (1-y)*(1-z) - t*entropy p z) := by
  refine (add_le_add (Real.exp_le_exp.mpr (neg_le_neg ha))
    (Real.exp_le_exp.mpr (neg_le_neg hb))).trans ?_
  refine (l5_inverse hi).le.trans ((under_le f).trans (Real.exp_le_exp.mpr (hf.trans ?_)))
  exact sub_le_sub (add_le_add hy.le le_rfl) (mul_le_mul_of_nonneg_left hd ht.le)

-- Only the column, slope, prices and density are used by Estimate and
-- Transfer. OneColumn has already eliminated the auxiliary test parameters.
private noncomputable def l5_test (r : Raw 1) (p : ℝ) : Test (Fin 1) where
  col := fixedCol (by decide)
  t := r.t
  p := fun _ => p
  A := fun _ => r.a 0 / r.t 0
  a := r.a
  b := fun _ => 0
  z := fun _ _ => 0
  e := fun _ => 0
  w := fun _ _ => 0
  C := 0
  Q := fun _ => 0

private theorem l5_estimate {r : Raw 1} {p : ℝ} (ht : 0 < r.t 0)
    (hc : OneColumn p (r.a 0 / r.t 0) (r.t 0) (r.a 1) (r.a 2)) :
    Estimate (l5_test r p) := by
  obtain ⟨ρ, hρ, K, hK⟩ := hc
  refine ⟨ρ, hρ, K, ?_⟩
  intro V _ _ χ L k X Y hsym ha hd
  have h := hK V χ X (Y 0) (k 0) (k 1) (k 2) (L 0) hsym ha.Xne (ha.Yne 0)
    (ha.together 0) (ha.rows 1) (ha.rows 2) (ha.bound 0) (hd 0)
  rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ ht.ne'] at h
  simp only [l5_test, charge, dot, Fin.sum_univ_one, Fin.sum_univ_three]
  exact h.trans_eq (by ring)

private theorem l5_window (transfer : Transfer) {s : Data} {n i : ℕ} {r : Raw 1}
    {d : Rates} {p : ℝ} (auth : Authorized s n i r (by decide)) (hp : p ≤ d 0)
    (hc : OneColumn p (r.a 0 / r.t 0) (r.t 0) (r.a 1) (r.a 2)) :
    Window (realBook s) n (realBook s i) d := by
  have ht := auth.2.1
  refine transfer (l5_test r p) _ _ _ _ ht ?_ ?_ auth.2.2 (l5_estimate (ht 0) hc)
  · intro j
    rw [Subsingleton.elim j 0]
    exact hp
  · intro j
    rw [Subsingleton.elim j 0]
    exact (mul_div_cancel₀ (r.a 0) (ht 0).ne').symm

theorem first_sound (mixRule : MixClaim) (walk : OfferClaim) (transfer : Transfer)
    (divRule : Page.Checked.DivSound) : FirstSound := by
  intro s n i h d hd
  rcases h with ⟨p, he⟩ | ⟨l, h⟩
  · exact (l5_empty hd he).elim
  simp only [linearTest, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨checks, active⟩, he₁⟩, he₂⟩, hf⟩, hi⟩ := h
  obtain ⟨⟨⟨⟨data, lp⟩, lm⟩, ly⟩, divH⟩ := checks
  obtain ⟨⟨⟨⟨valid, hy⟩, hy'⟩, hz⟩, hz'⟩ := data
  obtain ⟨⟨⟨hmix, hlim⟩, hp⟩, hp'⟩ := valid
  have auth := mixRule s n i l.r (by decide) hmix
  have ha := auth.1
  have ht := auth.2.1 0
  obtain ⟨hpmin, hpmax⟩ := l5_range hp hp'
  obtain ⟨hy0, hy1⟩ := l5_pct_range hy hy'
  obtain ⟨hz0, hz1⟩ := l5_pct_range hz hz'
  refine l5_window transfer auth (l5_threshold hd hlim).le ?_
  refine walk _ _ _ _ _ (pct l.y).val (pct l.z).val hpmin hpmax (div_pos (ha 0) ht)
    ht (ha 1) (ha 2) hy0 hy1 hz0 hz1 ?_ ?_
  · have hm := log_lower lm
    rw [Fr.val_sub, one_val] at hm
    simp only [smaller_iff, Fr.val_add, Fr.val_mul, Fr.val_neg, Fr.val_sub, one_val,
      l5_t, l5_a] at active
    exact l5_active ht hz0 (log_lower lp) hm active
  · have hp0 : 0 < (fraction l.p).val := lt_trans (by norm_num) hpmin
    have hdiv := divRule _ _ _ hp0 hpmax.le hz0 hz1 divH
    simp only [atMost_iff, Fr.val_sub, Fr.val_add, Fr.val_mul, one_val, l5_t, l5_a]
      at he₁ he₂ hf
    exact l5_inactive ht (log_lower ly) hdiv he₁ he₂ hf hi

end Page.Affine
