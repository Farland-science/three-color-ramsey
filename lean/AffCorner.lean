module

public import AffVerify
public import AffLower

@[expose] public section

/-! On a closed square a bilinear expression is bounded above by
its four corner values. Terms with both exponents even contribute
at most their positive coefficient. -/
open Real
noncomputable section
namespace Page.Affine.Box

private theorem contribution {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1)
    (c : ℤ) (i j : ℕ) :
    (c:ℝ)*u^i*v^j ≤ |(c:ℝ)| := by
  apply (le_abs_self _).trans
  rw [abs_mul,abs_mul,abs_pow,abs_pow]
  exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) hv)).trans
    (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hu))

private theorem evenTerm {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1)
    (c : ℤ) (i j : ℕ) :
    (c:ℝ)*u^(2*i)*v^(2*j) ≤ ((max c 0:ℤ):ℝ) := by
  rcases le_total 0 c with h|h
  · have hr : (0:ℝ) ≤ c := by exact_mod_cast h
    rw [max_eq_left h]
    simpa only [abs_of_nonneg hr] using contribution hu hv c (2*i) (2*j)
  have hr : (c:ℝ) ≤ 0 := by exact_mod_cast h
  rw [max_eq_right h,Int.cast_zero,pow_mul,pow_mul]
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg hr (pow_nonneg (sq_nonneg u) i))
    (pow_nonneg (sq_nonneg v) j)

theorem corner_bound {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) (b c z : ℤ) :
    (b:ℝ)*u + c*v + z*u*v ≤ (corner b c z : ℝ) := by
  have left : (|b+c|+z:ℤ) ≤ corner b c z := le_max_left _ _
  have right : (|b-c|-z:ℤ) ≤ corner b c z := le_max_right _ _
  have pp := Int.cast_le (R:=ℝ) |>.mpr ((add_le_add (le_abs_self (b+c)) le_rfl).trans left)
  have mm := Int.cast_le (R:=ℝ) |>.mpr ((add_le_add (neg_le_abs (b+c)) le_rfl).trans left)
  have pm := Int.cast_le (R:=ℝ) |>.mpr ((sub_le_sub_right (le_abs_self (b-c)) z).trans right)
  have mp := Int.cast_le (R:=ℝ) |>.mpr ((sub_le_sub_right (neg_le_abs (b-c)) z).trans right)
  simp only [Int.cast_add,Int.cast_sub,Int.cast_neg] at pp mm pm mp
  have up : 0 ≤ 1+u := by linarith only [(abs_le.mp hu).1]
  have um : 0 ≤ 1-u := sub_nonneg.mpr (abs_le.mp hu).2
  have vp : 0 ≤ 1+v := by linarith only [(abs_le.mp hv).1]
  have vm : 0 ≤ 1-v := sub_nonneg.mpr (abs_le.mp hv).2
  linarith only [mul_le_mul_of_nonneg_left pp (mul_nonneg up vp),
    mul_le_mul_of_nonneg_left mm (mul_nonneg um vm),
    mul_le_mul_of_nonneg_left pm (mul_nonneg up vm),
    mul_le_mul_of_nonneg_left mp (mul_nonneg um vp)]


set_option maxHeartbeats 2400000 in
theorem fringe_bound (p : Coeff) {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    eval p u v ≤ (p.c00:ℝ)+p.c10*u+p.c01*v+p.c11*u*v+fringe p := by
  unfold eval fringe
  simp only [Int.cast_add,Int.cast_abs]
  linarith only [
    (show (p.c02:ℝ)*u^0*v^2 ≤ ((max p.c02 0:ℤ):ℝ) from evenTerm hu hv p.c02 0 1),
    (show (p.c20:ℝ)*u^2*v^0 ≤ ((max p.c20 0:ℤ):ℝ) from evenTerm hu hv p.c20 1 0),
    contribution hu hv p.c03 0 3,
    contribution hu hv p.c12 1 2,
    contribution hu hv p.c21 2 1,
    contribution hu hv p.c30 3 0,
    (show (p.c04:ℝ)*u^0*v^4 ≤ ((max p.c04 0:ℤ):ℝ) from evenTerm hu hv p.c04 0 2),
    contribution hu hv p.c13 1 3,
    (show (p.c22:ℝ)*u^2*v^2 ≤ ((max p.c22 0:ℤ):ℝ) from evenTerm hu hv p.c22 1 1),
    contribution hu hv p.c31 3 1,
    (show (p.c40:ℝ)*u^4*v^0 ≤ ((max p.c40 0:ℤ):ℝ) from evenTerm hu hv p.c40 2 0),
    contribution hu hv p.c05 0 5,
    contribution hu hv p.c14 1 4,
    contribution hu hv p.c23 2 3,
    contribution hu hv p.c32 3 2,
    contribution hu hv p.c41 4 1,
    contribution hu hv p.c50 5 0,
    (show (p.c06:ℝ)*u^0*v^6 ≤ ((max p.c06 0:ℤ):ℝ) from evenTerm hu hv p.c06 0 3),
    contribution hu hv p.c15 1 5,
    (show (p.c24:ℝ)*u^2*v^4 ≤ ((max p.c24 0:ℤ):ℝ) from evenTerm hu hv p.c24 1 2),
    contribution hu hv p.c33 3 3,
    (show (p.c42:ℝ)*u^4*v^2 ≤ ((max p.c42 0:ℤ):ℝ) from evenTerm hu hv p.c42 2 1),
    contribution hu hv p.c51 5 1,
    (show (p.c60:ℝ)*u^6*v^0 ≤ ((max p.c60 0:ℤ):ℝ) from evenTerm hu hv p.c60 3 0),
    contribution hu hv p.c07 0 7,
    contribution hu hv p.c16 1 6,
    contribution hu hv p.c25 2 5,
    contribution hu hv p.c34 3 4,
    contribution hu hv p.c43 4 3,
    contribution hu hv p.c52 5 2,
    contribution hu hv p.c61 6 1,
    contribution hu hv p.c70 7 0,
    (show (p.c08:ℝ)*u^0*v^8 ≤ ((max p.c08 0:ℤ):ℝ) from evenTerm hu hv p.c08 0 4),
    contribution hu hv p.c17 1 7,
    (show (p.c26:ℝ)*u^2*v^6 ≤ ((max p.c26 0:ℤ):ℝ) from evenTerm hu hv p.c26 1 3),
    contribution hu hv p.c35 3 5,
    (show (p.c44:ℝ)*u^4*v^4 ≤ ((max p.c44 0:ℤ):ℝ) from evenTerm hu hv p.c44 2 2),
    contribution hu hv p.c53 5 3,
    (show (p.c62:ℝ)*u^6*v^2 ≤ ((max p.c62 0:ℤ):ℝ) from evenTerm hu hv p.c62 3 1),
    contribution hu hv p.c71 7 1,
    (show (p.c80:ℝ)*u^8*v^0 ≤ ((max p.c80 0:ℤ):ℝ) from evenTerm hu hv p.c80 4 0),
    contribution hu hv p.c09 0 9,
    contribution hu hv p.c18 1 8,
    contribution hu hv p.c27 2 7,
    contribution hu hv p.c36 3 6,
    contribution hu hv p.c45 4 5,
    contribution hu hv p.c54 5 4,
    contribution hu hv p.c63 6 3,
    contribution hu hv p.c72 7 2,
    contribution hu hv p.c81 8 1,
    contribution hu hv p.c90 9 0]

theorem accepts_sound {p : Coeff} {K R : ℤ} {h : Aff} {u v C : ℝ}
    (ok : accepts p K R h = true) (hk : 0 < K) (hr : 0 < R)
    (hu : |u| ≤ 1) (hv : |v| ≤ 1) (lower : h.value u v ≤ (R:ℝ)*C) :
    eval p u v < (K:ℝ)*C := by
  have hk' : (0:ℝ) < K := by exact_mod_cast hk
  have hr' : (0:ℝ) < R := by exact_mod_cast hr
  have raw := of_decide_eq_true (show decide
    (corner (R*p.c10-K*h.b) (R*p.c01-K*h.c) (R*p.c11) + R*fringe p < K*h.a-R*p.c00)
    = true from ok)
  have ht := Int.cast_lt (R:=ℝ) |>.mpr raw
  have hc := corner_bound hu hv (R*p.c10-K*h.b) (R*p.c01-K*h.c) (R*p.c11)
  simp only [Int.cast_add,Int.cast_sub,Int.cast_mul] at ht hc
  unfold Aff.value at lower
  apply lt_of_mul_lt_mul_left _ hr'.le
  linarith only [ht,hc,mul_le_mul_of_nonneg_left lower hk'.le,
    mul_le_mul_of_nonneg_left (fringe_bound p hu hv) hr'.le]

end Page.Affine.Box
