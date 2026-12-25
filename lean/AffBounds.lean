module

public import AffCorner
public import AffBalance
public import AffTranslation
public import AffSafety

@[expose] public section

/-! The translated integer table gives an upper polynomial on the
entire square. Equality of the signed and natural translations and
the comparison with the affine lower bound are proved separately. -/
open Real
noncomputable section
namespace Page.Affine.Rapid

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
      (d:ℝ)^9*eval p (a/512) (t/512) := by
  unfold direct
  dsimp only
  rw [oriented,balance,Int.toNat_of_nonneg hd.le,Box.child_value _ _ _ _ _ _ _ _
    (axis_coord x d a) (axis_coord y d t),oriented,axis_axis,axis_axis]

end Page.Affine.Rapid

namespace Page.Affine.Box

theorem square_ok {p : Coeff} {H x y d R : ℤ} {h : Aff} {a t C : ℝ}
    (ok : accepts (Rapid.direct p x y d) (H*d^9) R h = true)
    (hh : 0 < H) (hd : 0 < d) (hr : 0 < R)
    (hu : |coord x d a| ≤ 1) (hv : |coord y d t| ≤ 1)
    (lower : h.value (coord x d a) (coord y d t) ≤ (R:ℝ)*C) :
    eval p (a/512) (t/512) < (H:ℝ)*C := by
  have a₁ := accepts_sound ok (by positivity) hr hu hv lower
  rw [Rapid.direct_eval p x y d hd,Int.cast_mul,Int.cast_pow,mul_comm (H:ℝ),mul_assoc] at a₁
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

end Page.Affine.Box
