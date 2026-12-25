module

public import AffData
public import PageTests

@[expose] public section

/-!
Degree-nine polynomial estimates and cube reduction for the affine test.
Adapted from PageGeometry for the data in AffData.
The only analytic input to the cube estimate is `SliceClaim`.
-/

open Finset Real
noncomputable section
namespace Page.Affine

/-! ### Polynomial estimates

For a sum of terms, evaluation at (1,1,1) counts the total coefficient mass.
Carry the three properties together through the addition tree in `Q`.
-/

private structure PolyFacts (f : ℝ → ℝ → ℝ → ℝ) : Prop where
  pos : Positive Col (fun x => f (x 0) (x 1) (x 2))
  swap : ∀ x y z, f x y z = f x z y
  bound : ∀ {M x y z : ℝ}, 1 ≤ M → |x| ≤ M → |y| ≤ M → |z| ≤ M →
    f x y z ≤ f 1 1 1 * M^9

private theorem facts_add {f g : ℝ → ℝ → ℝ → ℝ} (hf : PolyFacts f) (hg : PolyFacts g) :
    PolyFacts (fun x y z => f x y z + g x y z) where
  pos := hf.pos.add hg.pos
  swap x y z := congrArg₂ (· + ·) (hf.swap x y z) (hg.swap x y z)
  bound hM hx hy hz := by
    rw [add_mul]
    exact add_le_add (hf.bound hM hx hy hz) (hg.bound hM hx hy hz)

private theorem coord_pow (c : Col) (n : ℕ) :
    Positive Col (fun x => x c ^ n) := by
  induction n with
  | zero =>
    simp only [pow_zero]
    exact Positive.const 1 zero_le_one
  | succ n ih =>
    simp only [pow_succ]
    exact ih.mul (.coord c)

private theorem monomial_bound {M x y z : ℝ} (hM : 1 ≤ M)
    (hx : |x| ≤ M) (hy : |y| ≤ M) (hz : |z| ≤ M)
    {i j k : ℕ} (hd : i+j+k ≤ 9) : x^i * (y^j * z^k) ≤ M^9 := by
  have h0 := zero_le_one.trans hM
  apply (le_abs_self _).trans
  rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_pow]
  calc
    _ ≤ M^i * (M^j * M^k) := by
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg x) hx i)
        (mul_le_mul (pow_le_pow_left₀ (abs_nonneg y) hy j)
          (pow_le_pow_left₀ (abs_nonneg z) hz k) (by positivity) (by positivity))
        (by positivity) (by positivity)
    _ = M^(i+j+k) := by rw [pow_add, pow_add, mul_assoc]
    _ ≤ M^9 := pow_le_pow_right₀ hM hd

private theorem facts_term (i j k : ℕ) (n : ℝ) (hd : i+j+k ≤ 9) (hn : 0 ≤ n) :
    PolyFacts (fun x y z => term x y z i j k n) where
  pos := ((Positive.const (n/(2*10^20)) (by positivity)).mul (coord_pow 0 i)).mul
    (((coord_pow 1 j).mul (coord_pow 2 k)).add ((coord_pow 1 k).mul (coord_pow 2 j)))
  swap x y z := by unfold term; ring
  bound hM hx hy hz := by
    unfold term
    rw [mul_assoc, mul_add, one_pow, one_pow, one_pow]
    apply le_trans (mul_le_mul_of_nonneg_left
      (add_le_add (monomial_bound hM hx hy hz hd)
        (monomial_bound hM hx hy hz (i := i) (j := k) (k := j) (by omega)))
      (show 0 ≤ n/(2*10^20) by positivity))
    exact le_of_eq (by ring)

set_option maxHeartbeats 1500000 in
private theorem nonconstant_facts : PolyFacts (fun x y z => Q x y z - qConst) := by
  unfold Q
  simp only [add_sub_cancel_left]
  repeat' first | apply facts_add | (apply facts_term <;> norm_num)

private theorem term_mass (i j k : ℕ) (n : ℝ) :
    term 1 1 1 i j k n = n / 10^20 := by
  simp only [term, one_pow, mul_one]
  ring

set_option maxHeartbeats 1500000 in
private theorem mass : Q 1 1 1 = 296437569787679260223 / 10^20 := by
  simp only [Q, qConst, term_mass]
  norm_num

private theorem Q_swap (x y z : ℝ) : Q x y z = Q x z y :=
  sub_left_inj.mp (nonconstant_facts.swap x y z)

theorem poly_positive : Positive Col (fun x => Q (x 0) (x 1) (x 2) - qConst) :=
  nonconstant_facts.pos

private theorem growth_small {M : ℝ} (h1 : 1 ≤ M) (x : Rates) (hx : ∀ j, |x j| ≤ M) :
    Q (x 0) (x 1) (x 2) ≤ 3 * M^9 := by
  have hc : qConst ≤ qConst * M^9 :=
    le_mul_of_one_le_right (by norm_num [qConst]) (one_le_pow₀ h1)
  have hb := nonconstant_facts.bound h1 (hx 0) (hx 1) (hx 2)
  calc
    _ ≤ Q 1 1 1 * M^9 := by linarith only [hc, hb]
    _ ≤ 3 * M^9 := mul_le_mul_of_nonneg_right (by rw [mass]; norm_num)
      (pow_nonneg (zero_le_one.trans h1) _)

theorem poly_growth : GrowthClaim := by
  intro M hM x hx
  have h1 : 1 ≤ M := by linarith
  exact (growth_small h1 x hx).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg (zero_le_one.trans h1) _))

/-! ### Covering by slices -/

/-- A point in the closed interval of length d starting at u.
Use parameter zero when the interval collapses. -/
private theorem unit_parameter {u d y : ℝ} (lo : u ≤ y) (hi : y ≤ u + d) :
    ∃ e : ℝ, 0 ≤ e ∧ e ≤ 1 ∧ u + e*d = y := by
  rcases eq_or_lt_of_le (show 0 ≤ d by linarith) with hd | hd
  · exact ⟨0, le_rfl, zero_le_one, by linarith⟩
  · refine ⟨(y-u)/d, div_nonneg (sub_nonneg.mpr lo) hd.le, (div_le_one hd).mpr ?_, ?_⟩
    · linarith
    · rw [div_mul_cancel₀ _ hd.ne', add_sub_cancel]

/-- For a ≤ b ≤ c the shifted first coordinate can be a, b or c.
These are precisely orientations 0, 1 and 2. -/
private theorem sorted_slices (cert : SliceClaim) {a b c : ℝ}
    (ha : -512 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ 512) :
    Q (a-0.075) b c < rhs a ((b+c)/2) ∧
    Q (b-0.075) a c < rhs a ((b+c)/2) ∧
    Q (c-0.075) a b < rhs a ((b+c)/2) := by
  let t := (b+c)/2
  have hbt : b ≤ t := by dsimp [t]; linarith
  have htc : t ≤ c := by dsimp [t]; linarith
  have hs (o : Fin 3) := cert o a t
  obtain ⟨e, e0, e1, he⟩ := unit_parameter (d := t-a) hab (by linarith)
  -- Reflect the lower half across t. This also works for a = b = c.
  have hhigh : a + (1+(1-e))*(t-a) = c := by
    rw [add_mul, sub_mul, one_mul]
    dsimp [t] at he ⊢
    linarith
  have hlow : a + (0+e)*(t-a) = b := by rw [zero_add, he]
  have hcb : 2*t - b = c := by dsimp [t]; ring
  have hbc' : 2*t - c = b := by dsimp [t]; ring
  have h0 := hs 0 e ha (hab.trans hbt) (htc.trans hc) e0 e1
  have h1 := hs 1 e ha (hab.trans hbt) (htc.trans hc) e0 e1
  have h2 := hs 2 (1-e) ha (hab.trans hbt) (htc.trans hc)
    (sub_nonneg.mpr e1) (sub_le_self _ e0)
  dsimp [slice] at h0 h1 h2
  rw [hlow, hcb] at h0 h1
  rw [hhigh, hbc'] at h2
  exact ⟨h0, h1, h2⟩

/-- Only the last two arguments of the unshifted polynomial may be exchanged. -/
private theorem pair_slices (cert : SliceClaim) {a b c : ℝ}
    (ha : -512 ≤ a) (hab : a ≤ b) (hac : a ≤ c) (hb : b ≤ 512) (hc : c ≤ 512) :
    Q (a-0.075) b c < rhs a ((b+c)/2) ∧
    Q (b-0.075) a c < rhs a ((b+c)/2) := by
  rcases le_total b c with h | h
  · have hs := sorted_slices cert ha hab h hc
    exact ⟨hs.1, hs.2.1⟩
  · have hs := sorted_slices cert ha hac h hb
    rw [Q_swap (a-0.075), add_comm b c]
    exact ⟨hs.1, hs.2.2⟩

/-- For fixed sum, the active exponent increases with the selected coordinate
(slope 1 - 0.292). Only the two extra payments at the minimum are needed. -/
private theorem rhs_le_tests (x : Rates) (i c : Col) (h : shifted x i ≤ shifted x c) :
    rhs (shifted x i) (((∑ j, shifted x j) - shifted x i)/2) ≤
      activeValue x c + ∑ j, extraValue x j := by
  have ha : activeValue x i ≤ activeValue x c := by
    unfold activeValue
    exact Real.exp_le_exp.mpr (by linarith only [h])
  have he : extraValue x i ≤ ∑ j, extraValue x j := by
    apply single_le_sum (fun j _ => ?_) (mem_univ i)
    unfold extraValue
    positivity
  apply le_trans _ (add_le_add ha he)
  apply le_of_eq
  unfold rhs activeValue extraValue
  ring_nf

private theorem shifted_box (x : Rates) (hx : ∀ j, |x j| ≤ 500) (i : Col) :
    -512 ≤ shifted x i ∧ shifted x i ≤ 512 := by
  obtain ⟨lo, hi⟩ := abs_le.mp (hx i)
  fin_cases i <;> simp [shifted] at lo hi ⊢ <;> constructor <;> linarith

theorem geometry (cert : SliceClaim) : CubeClaim := by
  intro x hx c
  obtain ⟨i, _, hi⟩ := exists_min_image univ (shifted x) univ_nonempty
  have least (j : Col) := hi j (mem_univ j)
  have box := shifted_box x hx
  have pair (j k : Col) :=
    pair_slices cert (box i).1 (least j) (least k) (box j).2 (box k).2
  apply lt_of_lt_of_le _ (rhs_le_tests x i c (least c))
  have h0 : x 0 = shifted x 0 - 0.075 := (add_sub_cancel_right (x 0) 0.075).symm
  rw [h0, Fin.sum_univ_three]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> decide) with rfl | rfl | rfl
  · rw [show shifted x 0 + shifted x 1 + shifted x 2 - shifted x 0 =
        shifted x 1 + shifted x 2 by ring]
    exact (pair 1 2).1
  · rw [show shifted x 0 + shifted x 1 + shifted x 2 - shifted x 1 =
        shifted x 0 + shifted x 2 by ring]
    exact (pair 0 2).2
  · rw [add_sub_cancel_right, Q_swap]
    exact (pair 0 1).2

end Page.Affine
