module

public import AffineRaw
public import PageScaledExp
public import PageFraction

@[expose] public section

/-! Integer representation and purely computational tests for one profile row. -/
open Finset Real Profile Page.Cells
namespace Page.Checked

def scalar (n : ℤ) := Fr.frac n (10^20)
def under (n : ℤ) := Fr.frac (expFloor n) (10^60)
def one := Fr.integer 1
def smaller (a b : Fr) := Fr.below a b
def atMost (a b : Fr) := !Fr.below b a

def expUpper (z : ℤ) (x : Fr) := smaller one (under (-z) * x)
def logLower (x : Fr) (z : ℤ) := expUpper z x
def logUpper (x : Fr) (z : ℤ) := smaller x (under z)
def entropyPair (a b : ℕ) :=
  smaller (under a + under b) (under a * under b)

end Page.Checked
open Finset Real Profile Page.Cells
noncomputable section
namespace Page.Checked

@[simp] theorem scalar_val (n : ℤ) : (scalar n).val = (n:ℝ)/10^20 := by
  simp only [scalar,Fr.val_frac,Nat.cast_pow,Nat.cast_ofNat]

@[simp] theorem one_val : one.val = 1 := by simp [one]

@[simp] theorem smaller_iff (x y : Fr) : smaller x y = true ↔ x.val < y.val :=
  Fr.below_iff x y

@[simp] theorem atMost_iff (x y : Fr) : atMost x y = true ↔ x.val ≤ y.val := by
  rw [← not_lt,← Fr.below_iff]
  unfold atMost
  cases Fr.below y x <;> decide

theorem under_nn (a : ℤ) : 0 ≤ (under a).val := by
  simp only [under,Fr.val_frac,Int.cast_natCast]
  positivity

theorem under_le (a : ℤ) : (under a).val ≤ Real.exp (scalar a).val := by
  simp only [under,Fr.val_frac,Int.cast_natCast,Nat.cast_pow,Nat.cast_ofNat,scalar_val]
  exact expFloor_le a

theorem exp_upper {z : ℤ} {x : Fr} (h : expUpper z x = true) :
    Real.exp (scalar z).val < x.val := by
  have hu := (smaller_iff _ _).mp h
  rw [one_val,Fr.val_mul] at hu
  have hx := pos_of_mul_pos_right (zero_lt_one.trans hu) (under_nn _)
  have hh := hu.trans_le (mul_le_mul_of_nonneg_right (under_le _) hx.le)
  rw [scalar_val,Int.cast_neg,neg_div,Real.exp_neg,inv_mul_eq_div,one_lt_div (Real.exp_pos _)] at hh
  rwa [scalar_val]

theorem log_lower {z : ℤ} {x : Fr} (h : logLower x z = true) :
    (scalar z).val < Real.log x.val :=
  (Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans (exp_upper h))).mpr (exp_upper h)

theorem log_upper {z : ℤ} {x : Fr} (hx : 0 < x.val) (h : logUpper x z = true) :
    Real.log x.val < (scalar z).val :=
  (Real.log_lt_iff_lt_exp hx).mpr (((smaller_iff _ _).mp h).trans_le (under_le _))

theorem entropy_pair {a b : ℕ} (h : entropyPair a b = true) :
    Real.exp (-(scalar a).val)+Real.exp (-(scalar b).val) ≤ 1 := by
  have hh := (smaller_iff _ _).mp h
  rw [Fr.val_add,Fr.val_mul] at hh
  have hp := (add_nonneg (under_nn _) (under_nn _)).trans_lt hh
  have ha := pos_of_mul_pos_left hp (under_nn _)
  have hb := pos_of_mul_pos_right hp (under_nn _)
  rw [Real.exp_neg,Real.exp_neg,← one_div,← one_div]
  apply (add_le_add (one_div_le_one_div_of_le ha (under_le _))
    (one_div_le_one_div_of_le hb (under_le _))).trans
  field_simp
  linarith only [hh]

end Page.Checked


namespace Page.Checked
open Page.Cells

structure DivInfo where
  lr : ℤ
  lz : ℤ

def divTest (p z : Fr) (l : DivInfo) :=
  smaller (p*(one-z)+z) (p*under l.lr) && logUpper (one-z) l.lz

def divCeil (p z : Fr) (l : DivInfo) :=
  let M := p*(one-z)+z
  M*scalar l.lr + (one-M)*scalar l.lz

def DivSound : Prop :=
  ∀ p z l, 0 < p.val → p.val ≤ 1 → 0 < z.val → z.val < 1 → divTest p z l = true →
    entropy p.val z.val ≤ (divCeil p z l).val


end Page.Checked
