module

public import PageExp

@[expose] public section

/-! Exact rational operations for the interval certificates. There is
no reduction by gcd. The checker needs only integer arithmetic and the
kernel-computable exponential lower bound. -/
open Real
namespace Page.Cells

structure Fr where
  num : ℤ
  den : ℕ
  pos : 0 < den

namespace Fr

def frac (a : ℤ) (b : ℕ) (h : 0 < b := by decide) : Fr := ⟨a,b,h⟩
def integer (a : ℤ) : Fr := ⟨a,1,Nat.zero_lt_one⟩
def loc (a : ℤ) : Fr := ⟨a,10^8,by decide⟩
def angle (a : ℤ) : Fr := ⟨a,10^16,by decide⟩
def under (a : ℤ) : Fr := ⟨expFloor a,10^40,by decide⟩

instance : Add Fr where
  add x y := ⟨x.num*y.den+y.num*x.den,x.den*y.den,Nat.mul_pos x.pos y.pos⟩

instance : Sub Fr where
  sub x y := ⟨x.num*y.den-y.num*x.den,x.den*y.den,Nat.mul_pos x.pos y.pos⟩

instance : Neg Fr where
  neg x := ⟨-x.num,x.den,x.pos⟩

instance : Mul Fr where
  mul x y := ⟨x.num*y.num,x.den*y.den,Nat.mul_pos x.pos y.pos⟩

instance : Pow Fr ℕ where
  pow x n := ⟨x.num^n,x.den^n,pow_pos x.pos n⟩

def below (a b : Fr) : Bool := decide (a.num*b.den < b.num*a.den)
def zero (a : Fr) : Bool := decide (a.num = 0)
def high (a b : Fr) : Fr := if below a b then b else a

noncomputable def val (a : Fr) : ℝ := (a.num:ℝ)/a.den

theorem denpos (a : Fr) : (0:ℝ) < a.den := Nat.cast_pos.mpr a.pos

@[simp] theorem val_frac (a : ℤ) (b : ℕ) (h : 0 < b) :
    (frac a b h).val = (a:ℝ)/b := rfl

@[simp] theorem val_integer (a : ℤ) : (integer a).val = (a:ℝ) := by
  change (a:ℝ)/(1:ℕ) = a
  simp

@[simp] theorem val_loc (a : ℤ) : (loc a).val = (a:ℝ)/10^8 := by
  change (a:ℝ)/((10^8:ℕ):ℝ) = _
  norm_num

@[simp] theorem val_angle (a : ℤ) : (angle a).val = (a:ℝ)/10^16 := by
  change (a:ℝ)/((10^16:ℕ):ℝ) = _
  norm_num

theorem val_under (a : ℤ) : (under a).val ≤ Real.exp (angle a).val := by
  change (((expFloor a:ℕ):ℤ):ℝ)/((10^40:ℕ):ℝ) ≤ _
  rw [Int.cast_natCast,Nat.cast_pow,Nat.cast_ofNat,val_angle]
  exact expFloor_le a

theorem under_nn (a : ℤ) : 0 ≤ (under a).val := by
  change 0 ≤ (((expFloor a:ℕ):ℤ):ℝ)/((10^40:ℕ):ℝ)
  positivity

@[simp] theorem val_add (a b : Fr) : (a+b).val = a.val+b.val := by
  change ((a.num*b.den+b.num*a.den:ℤ):ℝ)/((a.den*b.den:ℕ):ℝ) = _
  unfold val
  push_cast
  have := a.denpos
  have := b.denpos
  field_simp

@[simp] theorem val_sub (a b : Fr) : (a-b).val = a.val-b.val := by
  change ((a.num*b.den-b.num*a.den:ℤ):ℝ)/((a.den*b.den:ℕ):ℝ) = _
  unfold val
  push_cast
  have := a.denpos
  have := b.denpos
  field_simp

@[simp] theorem val_neg (a : Fr) : (-a).val = -a.val := by
  change ((-a.num:ℤ):ℝ)/(a.den:ℝ) = _
  rw [Int.cast_neg,neg_div]
  rfl

@[simp] theorem val_mul (a b : Fr) : (a*b).val = a.val*b.val := by
  change ((a.num*b.num:ℤ):ℝ)/((a.den*b.den:ℕ):ℝ) = _
  unfold val
  rw [Int.cast_mul,Nat.cast_mul,mul_div_mul_comm]

@[simp] theorem val_pow (a : Fr) (n : ℕ) : (a^n).val = a.val^n := by
  change ((a.num^n:ℤ):ℝ)/((a.den^n:ℕ):ℝ) = _
  unfold val
  rw [Int.cast_pow,Nat.cast_pow,div_pow]

@[simp] theorem below_iff (a b : Fr) : below a b = true ↔ a.val < b.val := by
  rw [below,decide_eq_true_eq,val,val,div_lt_div_iff₀ a.denpos b.denpos]
  exact_mod_cast Iff.rfl

@[simp] theorem zero_iff (a : Fr) : zero a = true ↔ a.val = 0 := by
  rw [zero,decide_eq_true_eq,val,div_eq_zero_iff]
  simp only [a.denpos.ne',or_false,Int.cast_eq_zero]

@[simp] theorem val_high (a b : Fr) : (high a b).val = max a.val b.val := by
  unfold high
  split
  next h => exact (max_eq_right (below_iff a b |>.mp h).le).symm
  next h => exact (max_eq_left (not_lt.mp (fun hl => h ((below_iff a b).mpr hl)))).symm

end Fr
end Page.Cells

private alias fraction_congr := Page.Cells.Fr.frac.congr_simp
