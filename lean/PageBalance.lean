module

public import PageNat

@[expose] public section

/-! The fast evaluator splits each coefficient into two natural
numbers. This file verifies its equality to the signed formulas. -/
open Real
namespace Page.Fast

private theorem negative_nat (n : ℤ) : ((-n).toNat:ℤ) = n.toNat-n := by
  linarith only [Int.toNat_sub_toNat_neg n]

private theorem balance00 (p : Coeff) (x y d : ℕ) :
    (sub00 p x y d:ℤ)-(sub00 (opposite p) x y d:ℤ) = Box.sub00 p x y d := by
  simp only [sub00,opposite,Box.sub00]
  push_cast
  simp only [negative_nat]
  ring

private theorem balance01 (p : Coeff) (x y d : ℕ) :
    (sub01 p x y d:ℤ)-(sub01 (opposite p) x y d:ℤ) = Box.sub01 p x y d := by
  simp only [sub01,opposite,Box.sub01]
  push_cast
  simp only [negative_nat]
  ring

private theorem balance10 (p : Coeff) (x y d : ℕ) :
    (sub10 p x y d:ℤ)-(sub10 (opposite p) x y d:ℤ) = Box.sub10 p x y d := by
  simp only [sub10,opposite,Box.sub10]
  push_cast
  simp only [negative_nat]
  ring

private theorem balance02 (p : Coeff) (x y d : ℕ) :
    (sub02 p x y d:ℤ)-(sub02 (opposite p) x y d:ℤ) = Box.sub02 p x y d := by
  simp only [sub02,opposite,Box.sub02]
  push_cast
  simp only [negative_nat]
  ring

private theorem balance11 (p : Coeff) (x y d : ℕ) :
    (sub11 p x y d:ℤ)-(sub11 (opposite p) x y d:ℤ) = Box.sub11 p x y d := by
  simp only [sub11,opposite,Box.sub11]
  push_cast
  simp only [negative_nat]
  ring

private theorem balance20 (p : Coeff) (x y d : ℕ) :
    (sub20 p x y d:ℤ)-(sub20 (opposite p) x y d:ℤ) = Box.sub20 p x y d := by
  simp only [sub20,opposite,Box.sub20]
  push_cast
  simp only [negative_nat]
  ring

private theorem balance03 (p : Coeff) (x y d : ℕ) :
    (sub03 p x y d:ℤ)-(sub03 (opposite p) x y d:ℤ) = Box.sub03 p x y d := by
  simp only [sub03,opposite,Box.sub03]
  push_cast
  simp only [negative_nat]
  ring

private theorem balance12 (p : Coeff) (x y d : ℕ) :
    (sub12 p x y d:ℤ)-(sub12 (opposite p) x y d:ℤ) = Box.sub12 p x y d := by
  simp only [sub12,opposite,Box.sub12]
  push_cast
  simp only [negative_nat]
  ring

private theorem balance21 (p : Coeff) (x y d : ℕ) :
    (sub21 p x y d:ℤ)-(sub21 (opposite p) x y d:ℤ) = Box.sub21 p x y d := by
  simp only [sub21,opposite,Box.sub21]
  push_cast
  simp only [negative_nat]
  ring

private theorem balance30 (p : Coeff) (x y d : ℕ) :
    (sub30 p x y d:ℤ)-(sub30 (opposite p) x y d:ℤ) = Box.sub30 p x y d := by
  simp only [sub30,opposite,Box.sub30]
  push_cast
  simp only [negative_nat]
  ring

private theorem balance04 (p : Coeff) (x y d : ℕ) :
    (sub04 p x y d:ℤ)-(sub04 (opposite p) x y d:ℤ) = Box.sub04 p x y d := by
  simp only [sub04,opposite,Box.sub04]
  push_cast
  simp only [negative_nat]
  ring

private theorem balance13 (p : Coeff) (x y d : ℕ) :
    (sub13 p x y d:ℤ)-(sub13 (opposite p) x y d:ℤ) = Box.sub13 p x y d := by
  simp only [sub13,opposite,Box.sub13]
  push_cast
  simp only [negative_nat]
  ring

private theorem balance22 (p : Coeff) (x y d : ℕ) :
    (sub22 p x y d:ℤ)-(sub22 (opposite p) x y d:ℤ) = Box.sub22 p x y d := by
  simp only [sub22,opposite,Box.sub22]
  push_cast
  simp only [negative_nat]
  ring

private theorem balance31 (p : Coeff) (x y d : ℕ) :
    (sub31 p x y d:ℤ)-(sub31 (opposite p) x y d:ℤ) = Box.sub31 p x y d := by
  simp only [sub31,opposite,Box.sub31]
  push_cast
  simp only [negative_nat]
  ring

private theorem balance40 (p : Coeff) (x y d : ℕ) :
    (sub40 p x y d:ℤ)-(sub40 (opposite p) x y d:ℤ) = Box.sub40 p x y d := by
  simp only [sub40,opposite,Box.sub40]
  push_cast
  simp only [negative_nat]
  ring

private theorem balance05 (p : Coeff) (x y d : ℕ) :
    (sub05 p x y d:ℤ)-(sub05 (opposite p) x y d:ℤ) = Box.sub05 p x y d := by
  simp only [sub05,opposite,Box.sub05]
  push_cast
  simp only [negative_nat]
  ring

private theorem balance14 (p : Coeff) (x y d : ℕ) :
    (sub14 p x y d:ℤ)-(sub14 (opposite p) x y d:ℤ) = Box.sub14 p x y d := by
  simp only [sub14,opposite,Box.sub14]
  push_cast
  simp only [negative_nat]
  ring

private theorem balance23 (p : Coeff) (x y d : ℕ) :
    (sub23 p x y d:ℤ)-(sub23 (opposite p) x y d:ℤ) = Box.sub23 p x y d := by
  simp only [sub23,opposite,Box.sub23]
  push_cast
  simp only [negative_nat]
  ring

private theorem balance32 (p : Coeff) (x y d : ℕ) :
    (sub32 p x y d:ℤ)-(sub32 (opposite p) x y d:ℤ) = Box.sub32 p x y d := by
  simp only [sub32,opposite,Box.sub32]
  push_cast
  simp only [negative_nat]
  ring

private theorem balance41 (p : Coeff) (x y d : ℕ) :
    (sub41 p x y d:ℤ)-(sub41 (opposite p) x y d:ℤ) = Box.sub41 p x y d := by
  simp only [sub41,opposite,Box.sub41]
  push_cast
  simp only [negative_nat]
  ring

private theorem balance50 (p : Coeff) (x y d : ℕ) :
    (sub50 p x y d:ℤ)-(sub50 (opposite p) x y d:ℤ) = Box.sub50 p x y d := by
  simp only [sub50,opposite,Box.sub50]
  push_cast
  simp only [negative_nat]
  ring

private theorem balance06 (p : Coeff) (x y d : ℕ) :
    (sub06 p x y d:ℤ)-(sub06 (opposite p) x y d:ℤ) = Box.sub06 p x y d := by
  simp only [sub06,opposite,Box.sub06]
  push_cast
  simp only [negative_nat]
  ring

private theorem balance15 (p : Coeff) (x y d : ℕ) :
    (sub15 p x y d:ℤ)-(sub15 (opposite p) x y d:ℤ) = Box.sub15 p x y d := by
  simp only [sub15,opposite,Box.sub15]
  push_cast
  simp only [negative_nat]
  ring

private theorem balance24 (p : Coeff) (x y d : ℕ) :
    (sub24 p x y d:ℤ)-(sub24 (opposite p) x y d:ℤ) = Box.sub24 p x y d := by
  simp only [sub24,opposite,Box.sub24]
  push_cast
  simp only [negative_nat]
  ring

private theorem balance33 (p : Coeff) (x y d : ℕ) :
    (sub33 p x y d:ℤ)-(sub33 (opposite p) x y d:ℤ) = Box.sub33 p x y d := by
  simp only [sub33,opposite,Box.sub33]
  push_cast
  simp only [negative_nat]
  ring

private theorem balance42 (p : Coeff) (x y d : ℕ) :
    (sub42 p x y d:ℤ)-(sub42 (opposite p) x y d:ℤ) = Box.sub42 p x y d := by
  simp only [sub42,opposite,Box.sub42]
  push_cast
  simp only [negative_nat]
  ring

private theorem balance51 (p : Coeff) (x y d : ℕ) :
    (sub51 p x y d:ℤ)-(sub51 (opposite p) x y d:ℤ) = Box.sub51 p x y d := by
  simp only [sub51,opposite,Box.sub51]
  push_cast
  simp only [negative_nat]
  ring

private theorem balance60 (p : Coeff) (x y d : ℕ) :
    (sub60 p x y d:ℤ)-(sub60 (opposite p) x y d:ℤ) = Box.sub60 p x y d := by
  simp only [sub60,opposite,Box.sub60]
  push_cast
  simp only [negative_nat]
  ring

private theorem balance07 (p : Coeff) (x y d : ℕ) :
    (sub07 p x y d:ℤ)-(sub07 (opposite p) x y d:ℤ) = Box.sub07 p x y d := by
  exact Int.toNat_sub_toNat_neg _

private theorem balance16 (p : Coeff) (x y d : ℕ) :
    (sub16 p x y d:ℤ)-(sub16 (opposite p) x y d:ℤ) = Box.sub16 p x y d := by
  exact Int.toNat_sub_toNat_neg _

private theorem balance25 (p : Coeff) (x y d : ℕ) :
    (sub25 p x y d:ℤ)-(sub25 (opposite p) x y d:ℤ) = Box.sub25 p x y d := by
  exact Int.toNat_sub_toNat_neg _

private theorem balance34 (p : Coeff) (x y d : ℕ) :
    (sub34 p x y d:ℤ)-(sub34 (opposite p) x y d:ℤ) = Box.sub34 p x y d := by
  exact Int.toNat_sub_toNat_neg _

private theorem balance43 (p : Coeff) (x y d : ℕ) :
    (sub43 p x y d:ℤ)-(sub43 (opposite p) x y d:ℤ) = Box.sub43 p x y d := by
  exact Int.toNat_sub_toNat_neg _

private theorem balance52 (p : Coeff) (x y d : ℕ) :
    (sub52 p x y d:ℤ)-(sub52 (opposite p) x y d:ℤ) = Box.sub52 p x y d := by
  exact Int.toNat_sub_toNat_neg _

private theorem balance61 (p : Coeff) (x y d : ℕ) :
    (sub61 p x y d:ℤ)-(sub61 (opposite p) x y d:ℤ) = Box.sub61 p x y d := by
  exact Int.toNat_sub_toNat_neg _

private theorem balance70 (p : Coeff) (x y d : ℕ) :
    (sub70 p x y d:ℤ)-(sub70 (opposite p) x y d:ℤ) = Box.sub70 p x y d := by
  exact Int.toNat_sub_toNat_neg _

theorem balance (p : Coeff) (x y d : ℕ) :
    child p x y d = Box.child p x y d := by
  simp only [child,Box.child,balance00,balance01,balance10,balance02,balance11,balance20,balance03,balance12,balance21,balance30,balance04,balance13,balance22,balance31,balance40,balance05,balance14,balance23,balance32,balance41,balance50,balance06,balance15,balance24,balance33,balance42,balance51,balance60,balance07,balance16,balance25,balance34,balance43,balance52,balance61,balance70]

def axis (b : Bool) (x : ℝ) := if b then -x else x

set_option maxHeartbeats 3000000 in
theorem oriented (p : Coeff) (a b : Bool) (x y : ℝ) :
    eval (orient p a b) x y = eval p (axis a x) (axis b y) := by
  cases a <;> cases b <;> simp only [axis,orient,eval,ite_true,ite_false,
    Bool.false_eq_true,Int.cast_neg] <;> ring

end Page.Fast
