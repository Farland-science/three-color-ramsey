module

public import AffQuad

@[expose] public section

/-! Homogeneous translation of a bivariate polynomial on a dyadic
box. This identity is polynomial, with arbitrary real coordinates. -/
namespace Page.Affine.Box

-- Expanding the two translated powers sends the input field (i,j)
-- to output (a,b) with factor choose i a * choose j b and with
-- powers i-a, j-b, 9-i-j on the two offsets and the scale.
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem translated (p : Coeff) (sx sy d : ℤ) (u v : ℝ) :
    eval (child p sx sy d) u v =
    ((((((p.c00:ℝ)*(sx+u)^0*(sy+v)^0*(d:ℝ)^9 +
    ((p.c01:ℝ)*(sx+u)^0*(sy+v)^1*(d:ℝ)^8 +
    (p.c10:ℝ)*(sx+u)^1*(sy+v)^0*(d:ℝ)^8)) +
    ((p.c02:ℝ)*(sx+u)^0*(sy+v)^2*(d:ℝ)^7 +
    ((p.c11:ℝ)*(sx+u)^1*(sy+v)^1*(d:ℝ)^7 +
    (p.c20:ℝ)*(sx+u)^2*(sy+v)^0*(d:ℝ)^7))) +
    (((p.c03:ℝ)*(sx+u)^0*(sy+v)^3*(d:ℝ)^6 +
    ((p.c12:ℝ)*(sx+u)^1*(sy+v)^2*(d:ℝ)^6 +
    (p.c21:ℝ)*(sx+u)^2*(sy+v)^1*(d:ℝ)^6)) +
    (((p.c30:ℝ)*(sx+u)^3*(sy+v)^0*(d:ℝ)^6 +
    (p.c04:ℝ)*(sx+u)^0*(sy+v)^4*(d:ℝ)^5) +
    ((p.c13:ℝ)*(sx+u)^1*(sy+v)^3*(d:ℝ)^5 +
    (p.c22:ℝ)*(sx+u)^2*(sy+v)^2*(d:ℝ)^5)))) +
    ((((p.c31:ℝ)*(sx+u)^3*(sy+v)^1*(d:ℝ)^5 +
    ((p.c40:ℝ)*(sx+u)^4*(sy+v)^0*(d:ℝ)^5 +
    (p.c05:ℝ)*(sx+u)^0*(sy+v)^5*(d:ℝ)^4)) +
    (((p.c14:ℝ)*(sx+u)^1*(sy+v)^4*(d:ℝ)^4 +
    (p.c23:ℝ)*(sx+u)^2*(sy+v)^3*(d:ℝ)^4) +
    ((p.c32:ℝ)*(sx+u)^3*(sy+v)^2*(d:ℝ)^4 +
    (p.c41:ℝ)*(sx+u)^4*(sy+v)^1*(d:ℝ)^4))) +
    (((p.c50:ℝ)*(sx+u)^5*(sy+v)^0*(d:ℝ)^4 +
    ((p.c06:ℝ)*(sx+u)^0*(sy+v)^6*(d:ℝ)^3 +
    (p.c15:ℝ)*(sx+u)^1*(sy+v)^5*(d:ℝ)^3)) +
    (((p.c24:ℝ)*(sx+u)^2*(sy+v)^4*(d:ℝ)^3 +
    (p.c33:ℝ)*(sx+u)^3*(sy+v)^3*(d:ℝ)^3) +
    ((p.c42:ℝ)*(sx+u)^4*(sy+v)^2*(d:ℝ)^3 +
    (p.c51:ℝ)*(sx+u)^5*(sy+v)^1*(d:ℝ)^3))))) +
    (((((p.c60:ℝ)*(sx+u)^6*(sy+v)^0*(d:ℝ)^3 +
    ((p.c07:ℝ)*(sx+u)^0*(sy+v)^7*(d:ℝ)^2 +
    (p.c16:ℝ)*(sx+u)^1*(sy+v)^6*(d:ℝ)^2)) +
    (((p.c25:ℝ)*(sx+u)^2*(sy+v)^5*(d:ℝ)^2 +
    (p.c34:ℝ)*(sx+u)^3*(sy+v)^4*(d:ℝ)^2) +
    ((p.c43:ℝ)*(sx+u)^4*(sy+v)^3*(d:ℝ)^2 +
    (p.c52:ℝ)*(sx+u)^5*(sy+v)^2*(d:ℝ)^2))) +
    (((p.c61:ℝ)*(sx+u)^6*(sy+v)^1*(d:ℝ)^2 +
    ((p.c70:ℝ)*(sx+u)^7*(sy+v)^0*(d:ℝ)^2 +
    (p.c08:ℝ)*(sx+u)^0*(sy+v)^8*(d:ℝ)^1)) +
    (((p.c17:ℝ)*(sx+u)^1*(sy+v)^7*(d:ℝ)^1 +
    (p.c26:ℝ)*(sx+u)^2*(sy+v)^6*(d:ℝ)^1) +
    ((p.c35:ℝ)*(sx+u)^3*(sy+v)^5*(d:ℝ)^1 +
    (p.c44:ℝ)*(sx+u)^4*(sy+v)^4*(d:ℝ)^1)))) +
    ((((p.c53:ℝ)*(sx+u)^5*(sy+v)^3*(d:ℝ)^1 +
    ((p.c62:ℝ)*(sx+u)^6*(sy+v)^2*(d:ℝ)^1 +
    (p.c71:ℝ)*(sx+u)^7*(sy+v)^1*(d:ℝ)^1)) +
    (((p.c80:ℝ)*(sx+u)^8*(sy+v)^0*(d:ℝ)^1 +
    (p.c09:ℝ)*(sx+u)^0*(sy+v)^9*(d:ℝ)^0) +
    ((p.c18:ℝ)*(sx+u)^1*(sy+v)^8*(d:ℝ)^0 +
    (p.c27:ℝ)*(sx+u)^2*(sy+v)^7*(d:ℝ)^0))) +
    (((p.c36:ℝ)*(sx+u)^3*(sy+v)^6*(d:ℝ)^0 +
    ((p.c45:ℝ)*(sx+u)^4*(sy+v)^5*(d:ℝ)^0 +
    (p.c54:ℝ)*(sx+u)^5*(sy+v)^4*(d:ℝ)^0)) +
    (((p.c63:ℝ)*(sx+u)^6*(sy+v)^3*(d:ℝ)^0 +
    (p.c72:ℝ)*(sx+u)^7*(sy+v)^2*(d:ℝ)^0) +
    ((p.c81:ℝ)*(sx+u)^8*(sy+v)^1*(d:ℝ)^0 +
    (p.c90:ℝ)*(sx+u)^9*(sy+v)^0*(d:ℝ)^0)))))) := by
  simp only [eval, child,
    sub00, sub01, sub10, sub02, sub11, sub20, sub03, sub12, sub21, sub30,
    sub04, sub13, sub22, sub31, sub40, sub05, sub14, sub23, sub32, sub41,
    sub50, sub06, sub15, sub24, sub33, sub42, sub51, sub60, sub07, sub16,
    sub25, sub34, sub43, sub52, sub61, sub70, sub08, sub17, sub26, sub35,
    sub44, sub53, sub62, sub71, sub80, sub09, sub18, sub27, sub36, sub45,
    sub54, sub63, sub72, sub81, sub90,
    Int.cast_pow,Int.cast_mul,Int.cast_add,Int.cast_ofNat]
  ring

set_option maxHeartbeats 1500000 in
theorem child_value (p : Coeff) (sx sy d : ℤ) (x y u v : ℝ)
    (hx : (d:ℝ)*x=sx+u) (hy : (d:ℝ)*y=sy+v) :
    eval (child p sx sy d) u v = (d:ℝ)^9*eval p x y := by
  -- No cancellation of d is needed, including at d = 0.
  rw [translated]
  simp only [← hx,← hy,eval]
  ring

theorem term_bound {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) (c : ℤ) (i j : ℕ) :
    (c:ℝ)*u^i*v^j ≤ |(c:ℝ)| := by
  apply (le_abs_self _).trans
  rw [abs_mul,abs_mul,abs_pow,abs_pow]
  exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) hv)).trans
    (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hu))

set_option maxHeartbeats 800000 in
theorem tail_bound (p : Coeff) {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    eval p u v ≤ (p.c00:ℝ)+p.c10*u+p.c01*v+tail p := by
  -- The fields in eval appear in the order 00, 01, 10, then the fields of tail.
  rw [add_right_comm (p.c00 : ℝ)]
  unfold eval tail
  simp only [Int.cast_add, Int.cast_abs, add_assoc]
  refine add_le_add ?_ (add_le_add ?_ (add_le_add ?_ ?_))
  · simp
  · simp
  · simp
  · repeat' first | apply add_le_add | exact term_bound hu hv _ _ _

end Page.Affine.Box
