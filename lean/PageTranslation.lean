module

public import PageQuad

@[expose] public section

/-! Homogeneous translation of a bivariate polynomial on a dyadic
box. This identity is polynomial, with arbitrary real coordinates. -/
namespace Page.Box

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem translated (p : Coeff) (sx sy d : ℤ) (u v : ℝ) :
    eval (child p sx sy d) u v =
    ((((((p.c00:ℝ)*(sx+u)^0*(sy+v)^0*(d:ℝ)^7 +
    (p.c01:ℝ)*(sx+u)^0*(sy+v)^1*(d:ℝ)^6) +
    ((p.c10:ℝ)*(sx+u)^1*(sy+v)^0*(d:ℝ)^6 +
    (p.c02:ℝ)*(sx+u)^0*(sy+v)^2*(d:ℝ)^5)) +
    (((p.c11:ℝ)*(sx+u)^1*(sy+v)^1*(d:ℝ)^5 +
    (p.c20:ℝ)*(sx+u)^2*(sy+v)^0*(d:ℝ)^5) +
    ((p.c03:ℝ)*(sx+u)^0*(sy+v)^3*(d:ℝ)^4 +
    ((p.c12:ℝ)*(sx+u)^1*(sy+v)^2*(d:ℝ)^4 +
    (p.c21:ℝ)*(sx+u)^2*(sy+v)^1*(d:ℝ)^4)))) +
    ((((p.c30:ℝ)*(sx+u)^3*(sy+v)^0*(d:ℝ)^4 +
    (p.c04:ℝ)*(sx+u)^0*(sy+v)^4*(d:ℝ)^3) +
    ((p.c13:ℝ)*(sx+u)^1*(sy+v)^3*(d:ℝ)^3 +
    (p.c22:ℝ)*(sx+u)^2*(sy+v)^2*(d:ℝ)^3)) +
    (((p.c31:ℝ)*(sx+u)^3*(sy+v)^1*(d:ℝ)^3 +
    (p.c40:ℝ)*(sx+u)^4*(sy+v)^0*(d:ℝ)^3) +
    ((p.c05:ℝ)*(sx+u)^0*(sy+v)^5*(d:ℝ)^2 +
    ((p.c14:ℝ)*(sx+u)^1*(sy+v)^4*(d:ℝ)^2 +
    (p.c23:ℝ)*(sx+u)^2*(sy+v)^3*(d:ℝ)^2))))) +
    (((((p.c32:ℝ)*(sx+u)^3*(sy+v)^2*(d:ℝ)^2 +
    (p.c41:ℝ)*(sx+u)^4*(sy+v)^1*(d:ℝ)^2) +
    ((p.c50:ℝ)*(sx+u)^5*(sy+v)^0*(d:ℝ)^2 +
    (p.c06:ℝ)*(sx+u)^0*(sy+v)^6*(d:ℝ)^1)) +
    (((p.c15:ℝ)*(sx+u)^1*(sy+v)^5*(d:ℝ)^1 +
    (p.c24:ℝ)*(sx+u)^2*(sy+v)^4*(d:ℝ)^1) +
    ((p.c33:ℝ)*(sx+u)^3*(sy+v)^3*(d:ℝ)^1 +
    ((p.c42:ℝ)*(sx+u)^4*(sy+v)^2*(d:ℝ)^1 +
    (p.c51:ℝ)*(sx+u)^5*(sy+v)^1*(d:ℝ)^1)))) +
    ((((p.c60:ℝ)*(sx+u)^6*(sy+v)^0*(d:ℝ)^1 +
    (p.c07:ℝ)*(sx+u)^0*(sy+v)^7*(d:ℝ)^0) +
    ((p.c16:ℝ)*(sx+u)^1*(sy+v)^6*(d:ℝ)^0 +
    (p.c25:ℝ)*(sx+u)^2*(sy+v)^5*(d:ℝ)^0)) +
    (((p.c34:ℝ)*(sx+u)^3*(sy+v)^4*(d:ℝ)^0 +
    (p.c43:ℝ)*(sx+u)^4*(sy+v)^3*(d:ℝ)^0) +
    ((p.c52:ℝ)*(sx+u)^5*(sy+v)^2*(d:ℝ)^0 +
    ((p.c61:ℝ)*(sx+u)^6*(sy+v)^1*(d:ℝ)^0 +
    (p.c70:ℝ)*(sx+u)^7*(sy+v)^0*(d:ℝ)^0)))))) := by
  simp only [eval,child,sub00,sub01,sub10,sub02,sub11,sub20,sub03,sub12,sub21,sub30,sub04,sub13,sub22,sub31,sub40,sub05,sub14,sub23,sub32,sub41,sub50,sub06,sub15,sub24,sub33,sub42,sub51,sub60,sub07,sub16,sub25,sub34,sub43,sub52,sub61,sub70,
    Int.cast_pow,Int.cast_mul,Int.cast_add,Int.cast_ofNat]
  ring

set_option maxHeartbeats 1500000 in
theorem child_value (p : Coeff) (sx sy d : ℤ) (x y u v : ℝ)
    (hx : (d:ℝ)*x=sx+u) (hy : (d:ℝ)*y=sy+v) :
    eval (child p sx sy d) u v = (d:ℝ)^7*eval p x y := by
  rw [translated]
  simp only [← hx,← hy,eval]
  ring

end Page.Box
