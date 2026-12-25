module

public import PageBalance
public import PageTranslation
public import PageSafety

@[expose] public section

/-! The translated integer table gives an upper polynomial on the
entire square. Equality of the signed and natural translations and
the comparison with the affine lower bound are proved separately. -/
open Real
noncomputable section
namespace Page.Fast

theorem axis_axis (b : Bool) (x : ℝ) : axis b (axis b x) = x := by
  cases b <;> simp [axis]

theorem axis_coord (x d : ℤ) (a : ℝ) :
    (d:ℝ)*axis (decide (x<0)) (a/512) =
      ((x.natAbs:ℤ):ℝ)+axis (decide (x<0)) (Box.coord x d a) := by
  rw [Int.natCast_natAbs,Int.cast_abs]
  by_cases h : x < 0
  · have hx : (x:ℝ) < 0 := by exact_mod_cast h
    simp only [axis,h,decide_true,ite_true,abs_of_neg hx,Box.coord]
    ring
  have hx : (0:ℝ) ≤ x := by exact_mod_cast (not_lt.mp h)
  simp only [axis,decide_eq_true_eq,ite_eq_right h,abs_of_nonneg hx,Box.coord]
  ring

theorem direct_eval (p : Coeff) (x y d : ℤ) (hd : 0 < d) (a t : ℝ) :
    eval (direct p x y d) (Box.coord x d a) (Box.coord y d t) =
      (d:ℝ)^7*eval p (a/512) (t/512) := by
  unfold direct
  dsimp only
  rw [oriented,balance,Int.toNat_of_nonneg hd.le,Box.child_value _ _ _ _ _ _ _ _
    (axis_coord x d a) (axis_coord y d t),oriented,axis_axis,axis_axis]

end Page.Fast

namespace Page.Box

theorem term_bound {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) (c : ℤ) (i j : ℕ) :
    (c:ℝ)*u^i*v^j ≤ |(c:ℝ)| := by
  apply (le_abs_self _).trans
  rw [abs_mul,abs_mul,abs_pow,abs_pow]
  exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) hv)).trans
    (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hu))

set_option maxHeartbeats 800000 in
theorem tail_bound (p : Coeff) {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    eval p u v ≤ (p.c00:ℝ)+p.c10*u+p.c01*v+tail p := by
  unfold eval tail
  simp only [Int.cast_add,Int.cast_abs]
  linarith only [
    term_bound hu hv p.c02 0 2,
    term_bound hu hv p.c11 1 1,
    term_bound hu hv p.c20 2 0,
    term_bound hu hv p.c03 0 3,
    term_bound hu hv p.c12 1 2,
    term_bound hu hv p.c21 2 1,
    term_bound hu hv p.c30 3 0,
    term_bound hu hv p.c04 0 4,
    term_bound hu hv p.c13 1 3,
    term_bound hu hv p.c22 2 2,
    term_bound hu hv p.c31 3 1,
    term_bound hu hv p.c40 4 0,
    term_bound hu hv p.c05 0 5,
    term_bound hu hv p.c14 1 4,
    term_bound hu hv p.c23 2 3,
    term_bound hu hv p.c32 3 2,
    term_bound hu hv p.c41 4 1,
    term_bound hu hv p.c50 5 0,
    term_bound hu hv p.c06 0 6,
    term_bound hu hv p.c15 1 5,
    term_bound hu hv p.c24 2 4,
    term_bound hu hv p.c33 3 3,
    term_bound hu hv p.c42 4 2,
    term_bound hu hv p.c51 5 1,
    term_bound hu hv p.c60 6 0,
    term_bound hu hv p.c07 0 7,
    term_bound hu hv p.c16 1 6,
    term_bound hu hv p.c25 2 5,
    term_bound hu hv p.c34 3 4,
    term_bound hu hv p.c43 4 3,
    term_bound hu hv p.c52 5 2,
    term_bound hu hv p.c61 6 1,
    term_bound hu hv p.c70 7 0]

theorem times_bound {u : ℝ} (hu : |u| ≤ 1) (c : ℝ) : -(c*u) ≤ |c| := by
  apply (neg_le_abs _).trans
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) hu

theorem accepts_sound {p : Coeff} {K R : ℤ} {h : Aff} {u v C : ℝ}
    (ok : accepts p K R h = true) (hk : 0 < K) (hr : 0 < R)
    (hu : |u| ≤ 1) (hv : |v| ≤ 1) (lower : h.value u v ≤ (R:ℝ)*C) :
    eval p u v < (K:ℝ)*C := by
  have hk' : (0:ℝ) < K := by exact_mod_cast hk
  have hr' : (0:ℝ) < R := by exact_mod_cast hr
  have raw := of_decide_eq_true (show decide
    (|K*h.b-R*p.c10|+|K*h.c-R*p.c01|+R*tail p < K*h.a-R*p.c00) = true from ok)
  have ht := Int.cast_lt (R:=ℝ) |>.mpr raw
  simp only [Int.cast_add,Int.cast_abs,Int.cast_sub,Int.cast_mul] at ht
  have left := times_bound hu ((K:ℝ)*h.b-R*p.c10)
  have right := times_bound hv ((K:ℝ)*h.c-R*p.c01)
  unfold Aff.value at lower
  apply lt_of_mul_lt_mul_left _ hr'.le
  linarith only [ht,left,right,mul_le_mul_of_nonneg_left lower hk'.le,
    mul_le_mul_of_nonneg_left (tail_bound p hu hv) hr'.le]

theorem square_ok {p : Coeff} {H x y d R : ℤ} {h : Aff} {a t C : ℝ}
    (ok : accepts (Fast.direct p x y d) (H*d^7) R h = true)
    (hh : 0 < H) (hd : 0 < d) (hr : 0 < R)
    (hu : |coord x d a| ≤ 1) (hv : |coord y d t| ≤ 1)
    (lower : h.value (coord x d a) (coord y d t) ≤ (R:ℝ)*C) :
    eval p (a/512) (t/512) < (H:ℝ)*C := by
  have a₁ := accepts_sound ok (by positivity) hr hu hv lower
  rw [Fast.direct_eval p x y d hd,Int.cast_mul,Int.cast_pow,mul_comm (H:ℝ),mul_assoc] at a₁
  exact lt_of_mul_lt_mul_left a₁ (by positivity)

theorem original (p : Coeff) {H : ℤ} (hh : 0 < H) (cert : Certified p H 0 0 1)
    (a t : ℝ) (ha : -512 ≤ a) (hat : a ≤ t) (ht : t ≤ 512) :
    eval p (a/512) (t/512) < (H:ℝ)*rhs a t := by
  have check' : Verified (leafTest p H) 0 0 1 := cert
  refine full_triangle (P:=fun a t => eval p (a/512) (t/512) < (H:ℝ)*rhs a t)
    ?_ check' a t ha hat ht
  intro i j d hd ok x y hxy hi hj
  have h₀ := no_skip hd hxy hi hj
  simp only [leafTest,decide_eq_true_eq,Bool.or_eq_true] at ok
  have hl := lines_lower (512*i) (512*j) d hd hi hj
  rw [loc_coord hd,loc_coord hd] at hl
  exact square_ok (p:=p) (H:=H) (R:=10^49*(1000*d)) (h:=lines (512*i) (512*j) (1000*d))
    (ok.resolve_left h₀) hh hd (by positivity) hi hj hl

end Page.Box
