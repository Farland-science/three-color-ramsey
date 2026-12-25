module

public import TwinGeometry
public import TwinTangent

@[expose] public section

/-! Pass from checked half-squares to the three requested two-variable
comparisons by symmetry, preserving the exact coefficient table. -/
open Page.Box Real
noncomputable section
namespace Page.Twin

def Valid (i : Fin 6) : Prop :=
  Verified (leaf (coeffs i) (tilts i) (betas i) (muls i)) 0 0 1

theorem params (i : Fin 6) :
    (polys i).tilt = (tilts i:ℝ)/10^6 ∧
    (polys i).beta = (betas i:ℝ)/10^6 ∧
    (polys i).g = (muls i:ℝ)/10^6 ∧
    0 < (polys i).C ∧ 0 < (polys i).g ∧
    0 < (polys i).tilt ∧ (polys i).tilt ≤ 1 ∧
    0 < (polys i).beta ∧ (polys i).beta ≤ 1 := by
  fin_cases i <;> norm_num [polys,tilts,betas,muls]

theorem ordered {i : Fin 6} (ok : Valid i) (x y : ℝ)
    (hx : -512 ≤ x) (xy : x ≤ y) (hy : y ≤ 512) :
    (polys i).Q x y ≤ Real.exp (x+(polys i).tilt*y) + buffer x y ∧
    (polys i).Q x y ≤ (polys i).g * Real.exp ((polys i).beta*(x+y)) + buffer x y := by
  have hm : ∀ j, 0 ≤ muls j := by decide +kernel
  obtain ⟨he,hb,hg,_⟩ := params i
  obtain ⟨h₁,h₂⟩ := whole (coeffs i) (tilts i) (betas i) (muls i) (hm i)
    ok x y hx xy hy
  rw [row_value] at h₁ h₂
  have ha : lead 1000000 (tilts i) (10^11) x y = Real.exp (x+(polys i).tilt*y) := by
    rw [lead,he,Int.cast_pow,Int.cast_ofNat,Int.cast_ofNat]
    norm_num
  have hc : lead (betas i) (betas i) (muls i*10^5) x y =
      (polys i).g*Real.exp ((polys i).beta*(x+y)) := by
    rw [lead,hg,hb,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,mul_add]
    congr 1
    ring
  rw [ha] at h₁
  rw [hc] at h₂
  exact ⟨(lt_of_mul_lt_mul_left h₁ (by norm_num)).le,(lt_of_mul_lt_mul_left h₂ (by norm_num)).le⟩

theorem buffer_swap (x y : ℝ) : buffer y x = buffer x y := by
  rw [buffer,buffer,add_comm |y|]

theorem everywhere {i : Fin 6} (ok : Valid i) (x y : ℝ) (hx : |x| ≤ 512) (hy : |y| ≤ 512) :
    (polys i).Q x y ≤ Real.exp (x+(polys i).tilt*y) + buffer x y ∧
    (polys i).Q x y ≤ (polys i).g*Real.exp ((polys i).beta*(x+y)) + buffer x y := by
  rcases le_total x y with h | h
  · exact ordered ok x y (abs_le.mp hx).1 h (abs_le.mp hy).2
  obtain ⟨h₁,h₂⟩ := ordered ok y x (abs_le.mp hy).1 h (abs_le.mp hx).2
  rw [commute i y,buffer_swap x y] at h₁ h₂
  rw [add_comm y x] at h₂
  have ht := (params i).2.2.2.2.2.2.1
  have hg : y+(polys i).tilt*x ≤ x+(polys i).tilt*y := by
    linarith only [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr h)]
  exact ⟨h₁.trans (add_le_add_left (Real.exp_le_exp.mpr hg) _),h₂⟩

theorem shape_of {i : Fin 6} (ok : Valid i) : Shape (polys i) := by
  obtain ⟨_,_,_,hc,hg,ht,hu,hb,hv⟩ := params i
  refine ⟨hc,hg,ht,hu,hb,hv,positive i,growth i,
    fun x y hx hy => (everywhere ok x y hx hy).1,?_,
    fun x y hx hy => (everywhere ok x y hx hy).2⟩
  intro x y hx hy
  have h := (everywhere ok y x hy hx).1
  rwa [commute i y,buffer_swap x y] at h

end Page.Twin
