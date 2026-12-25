module

public import AffQuad

@[expose] public section

/-! Each of the three exponential terms contributes either a uniform
lower bound or a scaled tangent on the current square. -/
open Real
noncomputable section
namespace Page.Affine.Box

def loc (x d : ℤ) (z : ℝ) : ℝ := ((x:ℝ)+512*z)/d

def Aff.value (f : Aff) (u v : ℝ) : ℝ := (f.a:ℝ)+f.b*u+f.c*v

theorem rounded_le {a D : ℤ} (hd : 0 < D) :
    (rounded a D:ℝ) ≤ 10^40*Real.exp ((a:ℝ)/D) := by
  have hd' : (0:ℝ) < D := by exact_mod_cast hd
  have h₀ := Int.ediv_mul_le (a*10^16) hd.ne'
  have h₁ := Int.cast_le (R:=ℝ) |>.mpr h₀
  rw [Int.cast_mul,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] at h₁
  have h₂ : (((a*10^16/D : ℤ):ℝ)/10^16) ≤ (a:ℝ)/D :=
    (div_le_div_iff₀ (by norm_num) hd').mpr h₁
  rw [rounded,Int.cast_natCast,mul_comm ((10:ℝ)^40),← div_le_iff₀ (by norm_num : (0:ℝ) < 10^40)]
  exact (expFloor_le _).trans (Real.exp_le_exp.mpr h₂)

theorem rounded_nn (a D : ℤ) : (0:ℝ) ≤ rounded a D := by
  rw [rounded,Int.cast_natCast]
  positivity

theorem tangent {z x n c : ℝ} (hn : 0 < n) (hc : 0 ≤ c) (h : c ≤ 10^40*Real.exp (z/n)) :
    c*(n+x) ≤ 10^40*n*Real.exp ((z+x)/n) := by
  rcases le_total (n+x) 0 with hneg | hpos
  · exact (mul_nonpos_of_nonneg_of_nonpos hc hneg).trans (by positivity)
  have h₁ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (x/n)) hn.le
  rw [add_mul,div_mul_cancel₀ _ hn.ne',one_mul] at h₁
  have h₂ : n+x ≤ Real.exp (x/n)*n := by linarith only [h₁]
  apply (mul_le_mul h h₂ hpos (by positivity)).trans_eq
  rw [add_div,Real.exp_add]
  ring

theorem single_lower (x y D α β w : ℤ) (hd : 0 < D) (hw : 0 ≤ w)
    {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    (supportLine x y D α β w).value u v ≤
      10^40*(w:ℝ)*D*Real.exp ((α*((x:ℝ)+512*u)+β*((y:ℝ)+512*v))/D) := by
  have hd' : (0:ℝ) < D := by exact_mod_cast hd
  have hw' : (0:ℝ) ≤ w := by exact_mod_cast hw
  let z := α*x+β*y
  let r := (|α|+|β|)*512
  have h₁ : -(r:ℝ) ≤ (α:ℝ)*512*u+β*512*v := by
    have a : |(α:ℝ)*u| ≤ |(α:ℝ)| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) hu
    have b : |(β:ℝ)*v| ≤ |(β:ℝ)| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) hv
    unfold r
    push_cast
    linarith only [(abs_le.mp a).1,(abs_le.mp b).1]
  have h₂ : (α:ℝ)*((x:ℝ)+512*u)+β*((y:ℝ)+512*v) =
      (z:ℝ)+(α*512*u+β*512*v) := by
    unfold z
    push_cast
    ring
  rw [h₂]
  unfold supportLine
  dsimp only
  split
  · change (Aff.mk (rounded (z-r) D*w*D) 0 0).value u v ≤ _
    simp only [Aff.value,Int.cast_zero,zero_mul,add_zero,Int.cast_mul]
    have hh : (((z-r:ℤ):ℝ)/D) ≤ ((z:ℝ)+(α*512*u+β*512*v))/D := by
      apply div_le_div_of_nonneg_right _ hd'.le
      rw [Int.cast_sub]
      linarith only [h₁]
    have ht := (rounded_le (a:=z-r) hd).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hh) (by norm_num))
    linarith only [mul_le_mul_of_nonneg_right ht (mul_nonneg hw' hd'.le)]
  · change (Aff.mk (rounded z D*w*D) (rounded z D*w*α*512)
      (rounded z D*w*β*512)).value u v ≤ _
    simp only [Aff.value,Int.cast_mul,Int.cast_ofNat]
    have hh := tangent (x:=(α:ℝ)*512*u+β*512*v) hd' (rounded_nn z D) (rounded_le hd)
    linarith only [mul_le_mul_of_nonneg_right hh hw']

theorem lines_lower (x y d : ℤ) (hd : 0 < d) {u v : ℝ}
    (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    (lines x y (1000*d)).value u v ≤
      ((10^49*(1000*d):ℤ):ℝ)*rhs (loc x d u) (loc y d v) := by
  have h₀ : 0 < 1000*d := by positivity
  have h₁ := single_lower x y (1000*d) 1000 584 1000000000 h₀ (by norm_num) hu hv
  have h₂ := single_lower x y (1000*d) (-300) 0 39500 h₀ (by norm_num) hu hv
  have h₃ := single_lower x y (1000*d) (-300) 1570 500 h₀ (by norm_num) hu hv
  have hh : ∀ α β : ℤ, ((α:ℝ)*((x:ℝ)+512*u)+β*((y:ℝ)+512*v))/
        ((1000*d:ℤ):ℝ) = (α:ℝ)/1000*loc x d u + (β:ℝ)/1000*loc y d v := by
    intro α β
    unfold loc
    push_cast
    ring
  rw [hh] at h₁ h₂ h₃
  unfold lines
  dsimp only [Aff.value] at *
  simp only [Int.cast_add]
  unfold rhs
  norm_num only [Int.cast_ofNat,Int.cast_zero,Int.cast_mul,Int.cast_neg,Int.cast_pow,
    zero_div,zero_mul,add_zero,one_mul] at h₁ h₂ h₃ ⊢
  linarith only [h₁,h₂,h₃]

end Page.Affine.Box
