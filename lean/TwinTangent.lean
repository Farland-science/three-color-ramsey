module

public import TwinCheck
public import PageBounds

@[expose] public section

/-! Two simultaneous affine comparisons on one square. The additional
term uses the sign of each center coordinate. It is bounded above by
the absolute-value buffer even on a square that crosses an axis. -/
open Page.Box Real
noncomputable section
namespace Page.Twin

def lead (tx ty w : ℤ) (x y : ℝ) :=
  (w:ℝ)/10^11*Real.exp ((tx:ℝ)/10^6*x+(ty:ℝ)/10^6*y)

theorem primary (x y d tx ty w : ℤ) (hd : 0 < d) (hw : 0 ≤ w) {a t : ℝ}
    (hu : |coord x d a| ≤ 1) (hv : |coord y d t| ≤ 1) :
    (supportLine (512*x) (512*y) (1000000*d) tx ty w).value (coord x d a) (coord y d t) ≤
      ((10^51*(1000000*d):ℤ):ℝ)*lead tx ty w a t := by
  have h₀ : 0 < 1000000*d := by positivity
  have h := single_lower (512*x) (512*y) (1000000*d) tx ty w h₀ hw hu hv
  have e : ((tx:ℝ)*(((512*x:ℤ):ℝ)+512*coord x d a)+
      ty*(((512*y:ℤ):ℝ)+512*coord y d t))/((1000000*d:ℤ):ℝ) =
      (tx:ℝ)/10^6*a+(ty:ℝ)/10^6*t := by
    calc
      _ = (tx:ℝ)/10^6*loc (512*x) d (coord x d a)+
          (ty:ℝ)/10^6*loc (512*y) d (coord y d t) := by
        unfold loc
        push_cast
        ring
      _ = _ := by rw [loc_coord hd,loc_coord hd]
  rw [e] at h
  refine h.trans_eq ?_
  unfold lead
  push_cast
  ring

theorem sign_le (n : ℤ) (a : ℝ) : (sign n:ℝ)/10^6*a ≤ 0.268*|a| := by
  by_cases h : n < 0
  · rw [sign,ite_eq_left h,Int.cast_neg,Int.cast_ofNat]
    linarith only [neg_le_abs a]
  rw [sign,ite_eq_right h,Int.cast_ofNat]
  linarith only [le_abs_self a]

theorem signed_le (x y : ℤ) (a t : ℝ) :
    lead (sign x) (sign y) 1 a t ≤ buffer a t := by
  rw [lead,buffer,Int.cast_one]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  linarith only [sign_le x a,sign_le y t]

theorem tandem (x y d tx ty w : ℤ) (hd : 0 < d) (hw : 0 ≤ w) {a t : ℝ}
    (hu : |coord x d a| ≤ 1) (hv : |coord y d t| ≤ 1) :
    (lines (512*x) (512*y) (1000000*d) tx ty w).value (coord x d a) (coord y d t) ≤
      ((10^51*(1000000*d):ℤ):ℝ)*(lead tx ty w a t+buffer a t) := by
  have h₁ := primary x y d tx ty w hd hw hu hv
  have h₂ := primary x y d (sign (512*x)) (sign (512*y)) 1 hd (by norm_num) hu hv
  have hr : (0:ℝ) < ((10^51*(1000000*d):ℤ):ℝ) := by positivity
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_left (signed_le _ _ _ _) hr.le)
  unfold lines sumAff
  dsimp only [Aff.value] at *
  simp only [Int.cast_add]
  linarith only [h₁,h₃]

def Both (p : Coeff) (α β g : ℤ) (a t : ℝ) : Prop :=
    eval p (a/512) (t/512) < 10^19*(lead 1000000 α (10^11) a t+buffer a t) ∧
    eval p (a/512) (t/512) < 10^19*(lead β β (g*10^5) a t+buffer a t)

theorem whole (p : Coeff) (α β g : ℤ) (hg : 0 ≤ g)
    (cert : Verified (leaf p α β g) 0 0 1) (a t : ℝ)
    (ha : -512 ≤ a) (hat : a ≤ t) (ht : t ≤ 512) : Both p α β g a t := by
  refine full_triangle (P:=Both p α β g) ?_ cert a t ha hat ht
  intro x y d hd ok a t hat hu hv
  have hs := no_skip hd hat hu hv
  simp only [leaf,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨h₁,h₂⟩ := ok.resolve_left hs
  have hr : (0:ℤ) < 10^51*(1000000*d) := by positivity
  have hh : (0:ℤ) < 10^19 := by norm_num
  have h₃ := square_ok h₁ hh hd hr hu hv
    (tandem x y d 1000000 α (10^11) hd (by norm_num) hu hv)
  have h₄ := square_ok h₂ hh hd hr hu hv
    (tandem x y d β β (g*10^5) hd (by positivity) hu hv)
  unfold Both
  rw [Int.cast_pow,Int.cast_ofNat] at h₃ h₄
  exact ⟨h₃,h₄⟩

end Page.Twin
