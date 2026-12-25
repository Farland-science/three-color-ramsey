module

public import AffRapid
public import AffTranslation

@[expose] public section

/-! The fast evaluator splits each coefficient into two natural
numbers. This file verifies its equality to the signed formulas. -/
open Real
namespace Page.Affine.Rapid

private theorem negative_nat (n : ℤ) : ((-n).toNat:ℤ) = n.toNat-n := by
  linarith only [Int.toNat_sub_toNat_neg n]

set_option maxHeartbeats 2200000 in
private theorem balance00 (p : Coeff) (x y d : ℕ) :
    (sub00 p x y d:ℤ)-(sub00 (opposite p) x y d:ℤ) = Box.sub00 p x y d := by
  simp only [sub00,opposite,Box.sub00,part00,part01,part02,part03,part04,part05,part06,part07,part08,part09]
  push_cast
  simp only [negative_nat]
  ring

set_option maxHeartbeats 2200000 in
private theorem balance01 (p : Coeff) (x y d : ℕ) :
    (sub01 p x y d:ℤ)-(sub01 (opposite p) x y d:ℤ) = Box.sub01 p x y d := by
  simp only [sub01,opposite,Box.sub01,part01,part02,part03,part04,part05,part06,part07,part08,part09]
  push_cast
  simp only [negative_nat]
  ring

set_option maxHeartbeats 2200000 in
private theorem balance10 (p : Coeff) (x y d : ℕ) :
    (sub10 p x y d:ℤ)-(sub10 (opposite p) x y d:ℤ) = Box.sub10 p x y d := by
  simp only [sub10,opposite,Box.sub10,part10,part11,part12,part13,part14,part15,part16,part17,part18]
  push_cast
  simp only [negative_nat]
  ring

set_option maxHeartbeats 2200000 in
private theorem balance02 (p : Coeff) (x y d : ℕ) :
    (sub02 p x y d:ℤ)-(sub02 (opposite p) x y d:ℤ) = Box.sub02 p x y d := by
  simp only [sub02,opposite,Box.sub02,part02,part03,part04,part05,part06,part07,part08,part09]
  push_cast
  simp only [negative_nat]
  ring

set_option maxHeartbeats 2200000 in
private theorem balance11 (p : Coeff) (x y d : ℕ) :
    (sub11 p x y d:ℤ)-(sub11 (opposite p) x y d:ℤ) = Box.sub11 p x y d := by
  simp only [sub11,opposite,Box.sub11,part11,part12,part13,part14,part15,part16,part17,part18]
  push_cast
  simp only [negative_nat]
  ring

set_option maxHeartbeats 2200000 in
private theorem balance20 (p : Coeff) (x y d : ℕ) :
    (sub20 p x y d:ℤ)-(sub20 (opposite p) x y d:ℤ) = Box.sub20 p x y d := by
  simp only [sub20,opposite,Box.sub20,part20,part21,part22,part23,part24,part25,part26,part27]
  push_cast
  simp only [negative_nat]
  ring

set_option maxHeartbeats 2200000 in
private theorem balance03 (p : Coeff) (x y d : ℕ) :
    (sub03 p x y d:ℤ)-(sub03 (opposite p) x y d:ℤ) = Box.sub03 p x y d := by
  simp only [sub03,opposite,Box.sub03,part03,part04,part05,part06,part07,part08,part09]
  push_cast
  simp only [negative_nat]
  ring

set_option maxHeartbeats 2200000 in
private theorem balance12 (p : Coeff) (x y d : ℕ) :
    (sub12 p x y d:ℤ)-(sub12 (opposite p) x y d:ℤ) = Box.sub12 p x y d := by
  simp only [sub12,opposite,Box.sub12,part12,part13,part14,part15,part16,part17,part18]
  push_cast
  simp only [negative_nat]
  ring

set_option maxHeartbeats 2200000 in
private theorem balance21 (p : Coeff) (x y d : ℕ) :
    (sub21 p x y d:ℤ)-(sub21 (opposite p) x y d:ℤ) = Box.sub21 p x y d := by
  simp only [sub21,opposite,Box.sub21,part21,part22,part23,part24,part25,part26,part27]
  push_cast
  simp only [negative_nat]
  ring

set_option maxHeartbeats 2200000 in
private theorem balance30 (p : Coeff) (x y d : ℕ) :
    (sub30 p x y d:ℤ)-(sub30 (opposite p) x y d:ℤ) = Box.sub30 p x y d := by
  simp only [sub30,opposite,Box.sub30,part30,part31,part32,part33,part34,part35,part36]
  push_cast
  simp only [negative_nat]
  ring

set_option maxHeartbeats 2200000 in
private theorem balance04 (p : Coeff) (x y d : ℕ) :
    (sub04 p x y d:ℤ)-(sub04 (opposite p) x y d:ℤ) = Box.sub04 p x y d := by
  simp only [sub04,opposite,Box.sub04,part04,part05,part06,part07,part08,part09]
  push_cast
  simp only [negative_nat]
  ring

set_option maxHeartbeats 2200000 in
private theorem balance13 (p : Coeff) (x y d : ℕ) :
    (sub13 p x y d:ℤ)-(sub13 (opposite p) x y d:ℤ) = Box.sub13 p x y d := by
  simp only [sub13,opposite,Box.sub13,part13,part14,part15,part16,part17,part18]
  push_cast
  simp only [negative_nat]
  ring

set_option maxHeartbeats 2200000 in
private theorem balance22 (p : Coeff) (x y d : ℕ) :
    (sub22 p x y d:ℤ)-(sub22 (opposite p) x y d:ℤ) = Box.sub22 p x y d := by
  simp only [sub22,opposite,Box.sub22,part22,part23,part24,part25,part26,part27]
  push_cast
  simp only [negative_nat]
  ring

set_option maxHeartbeats 2200000 in
private theorem balance31 (p : Coeff) (x y d : ℕ) :
    (sub31 p x y d:ℤ)-(sub31 (opposite p) x y d:ℤ) = Box.sub31 p x y d := by
  simp only [sub31,opposite,Box.sub31,part31,part32,part33,part34,part35,part36]
  push_cast
  simp only [negative_nat]
  ring

set_option maxHeartbeats 2200000 in
private theorem balance40 (p : Coeff) (x y d : ℕ) :
    (sub40 p x y d:ℤ)-(sub40 (opposite p) x y d:ℤ) = Box.sub40 p x y d := by
  simp only [sub40,opposite,Box.sub40,part40,part41,part42,part43,part44,part45]
  push_cast
  simp only [negative_nat]
  ring

set_option maxHeartbeats 2200000 in
private theorem balance05 (p : Coeff) (x y d : ℕ) :
    (sub05 p x y d:ℤ)-(sub05 (opposite p) x y d:ℤ) = Box.sub05 p x y d := by
  simp only [sub05,opposite,Box.sub05,part05,part06,part07,part08,part09]
  push_cast
  simp only [negative_nat]
  ring

set_option maxHeartbeats 2200000 in
private theorem balance14 (p : Coeff) (x y d : ℕ) :
    (sub14 p x y d:ℤ)-(sub14 (opposite p) x y d:ℤ) = Box.sub14 p x y d := by
  simp only [sub14,opposite,Box.sub14,part14,part15,part16,part17,part18]
  push_cast
  simp only [negative_nat]
  ring

set_option maxHeartbeats 2200000 in
private theorem balance23 (p : Coeff) (x y d : ℕ) :
    (sub23 p x y d:ℤ)-(sub23 (opposite p) x y d:ℤ) = Box.sub23 p x y d := by
  simp only [sub23,opposite,Box.sub23,part23,part24,part25,part26,part27]
  push_cast
  simp only [negative_nat]
  ring

set_option maxHeartbeats 2200000 in
private theorem balance32 (p : Coeff) (x y d : ℕ) :
    (sub32 p x y d:ℤ)-(sub32 (opposite p) x y d:ℤ) = Box.sub32 p x y d := by
  simp only [sub32,opposite,Box.sub32,part32,part33,part34,part35,part36]
  push_cast
  simp only [negative_nat]
  ring

set_option maxHeartbeats 2200000 in
private theorem balance41 (p : Coeff) (x y d : ℕ) :
    (sub41 p x y d:ℤ)-(sub41 (opposite p) x y d:ℤ) = Box.sub41 p x y d := by
  simp only [sub41,opposite,Box.sub41,part41,part42,part43,part44,part45]
  push_cast
  simp only [negative_nat]
  ring

set_option maxHeartbeats 2200000 in
private theorem balance50 (p : Coeff) (x y d : ℕ) :
    (sub50 p x y d:ℤ)-(sub50 (opposite p) x y d:ℤ) = Box.sub50 p x y d := by
  simp only [sub50,opposite,Box.sub50,part50,part51,part52,part53,part54]
  push_cast
  simp only [negative_nat]
  ring

set_option maxHeartbeats 2200000 in
private theorem balance06 (p : Coeff) (x y d : ℕ) :
    (sub06 p x y d:ℤ)-(sub06 (opposite p) x y d:ℤ) = Box.sub06 p x y d := by
  simp only [sub06,opposite,Box.sub06,part06,part07,part08,part09]
  push_cast
  simp only [negative_nat]
  ring

set_option maxHeartbeats 2200000 in
private theorem balance15 (p : Coeff) (x y d : ℕ) :
    (sub15 p x y d:ℤ)-(sub15 (opposite p) x y d:ℤ) = Box.sub15 p x y d := by
  simp only [sub15,opposite,Box.sub15,part15,part16,part17,part18]
  push_cast
  simp only [negative_nat]
  ring

set_option maxHeartbeats 2200000 in
private theorem balance24 (p : Coeff) (x y d : ℕ) :
    (sub24 p x y d:ℤ)-(sub24 (opposite p) x y d:ℤ) = Box.sub24 p x y d := by
  simp only [sub24,opposite,Box.sub24,part24,part25,part26,part27]
  push_cast
  simp only [negative_nat]
  ring

set_option maxHeartbeats 2200000 in
private theorem balance33 (p : Coeff) (x y d : ℕ) :
    (sub33 p x y d:ℤ)-(sub33 (opposite p) x y d:ℤ) = Box.sub33 p x y d := by
  simp only [sub33,opposite,Box.sub33,part33,part34,part35,part36]
  push_cast
  simp only [negative_nat]
  ring

set_option maxHeartbeats 2200000 in
private theorem balance42 (p : Coeff) (x y d : ℕ) :
    (sub42 p x y d:ℤ)-(sub42 (opposite p) x y d:ℤ) = Box.sub42 p x y d := by
  simp only [sub42,opposite,Box.sub42,part42,part43,part44,part45]
  push_cast
  simp only [negative_nat]
  ring

set_option maxHeartbeats 2200000 in
private theorem balance51 (p : Coeff) (x y d : ℕ) :
    (sub51 p x y d:ℤ)-(sub51 (opposite p) x y d:ℤ) = Box.sub51 p x y d := by
  simp only [sub51,opposite,Box.sub51,part51,part52,part53,part54]
  push_cast
  simp only [negative_nat]
  ring

set_option maxHeartbeats 2200000 in
private theorem balance60 (p : Coeff) (x y d : ℕ) :
    (sub60 p x y d:ℤ)-(sub60 (opposite p) x y d:ℤ) = Box.sub60 p x y d := by
  simp only [sub60,opposite,Box.sub60,part60,part61,part62,part63]
  push_cast
  simp only [negative_nat]
  ring

set_option maxHeartbeats 2200000 in
private theorem balance07 (p : Coeff) (x y d : ℕ) :
    (sub07 p x y d:ℤ)-(sub07 (opposite p) x y d:ℤ) = Box.sub07 p x y d := by
  simp only [sub07,opposite,Box.sub07,part07,part08,part09]
  push_cast
  simp only [negative_nat]
  ring

set_option maxHeartbeats 2200000 in
private theorem balance16 (p : Coeff) (x y d : ℕ) :
    (sub16 p x y d:ℤ)-(sub16 (opposite p) x y d:ℤ) = Box.sub16 p x y d := by
  simp only [sub16,opposite,Box.sub16,part16,part17,part18]
  push_cast
  simp only [negative_nat]
  ring

set_option maxHeartbeats 2200000 in
private theorem balance25 (p : Coeff) (x y d : ℕ) :
    (sub25 p x y d:ℤ)-(sub25 (opposite p) x y d:ℤ) = Box.sub25 p x y d := by
  simp only [sub25,opposite,Box.sub25,part25,part26,part27]
  push_cast
  simp only [negative_nat]
  ring

set_option maxHeartbeats 2200000 in
private theorem balance34 (p : Coeff) (x y d : ℕ) :
    (sub34 p x y d:ℤ)-(sub34 (opposite p) x y d:ℤ) = Box.sub34 p x y d := by
  simp only [sub34,opposite,Box.sub34,part34,part35,part36]
  push_cast
  simp only [negative_nat]
  ring

set_option maxHeartbeats 2200000 in
private theorem balance43 (p : Coeff) (x y d : ℕ) :
    (sub43 p x y d:ℤ)-(sub43 (opposite p) x y d:ℤ) = Box.sub43 p x y d := by
  simp only [sub43,opposite,Box.sub43,part43,part44,part45]
  push_cast
  simp only [negative_nat]
  ring

set_option maxHeartbeats 2200000 in
private theorem balance52 (p : Coeff) (x y d : ℕ) :
    (sub52 p x y d:ℤ)-(sub52 (opposite p) x y d:ℤ) = Box.sub52 p x y d := by
  simp only [sub52,opposite,Box.sub52,part52,part53,part54]
  push_cast
  simp only [negative_nat]
  ring

set_option maxHeartbeats 2200000 in
private theorem balance61 (p : Coeff) (x y d : ℕ) :
    (sub61 p x y d:ℤ)-(sub61 (opposite p) x y d:ℤ) = Box.sub61 p x y d := by
  simp only [sub61,opposite,Box.sub61,part61,part62,part63]
  push_cast
  simp only [negative_nat]
  ring

set_option maxHeartbeats 2200000 in
private theorem balance70 (p : Coeff) (x y d : ℕ) :
    (sub70 p x y d:ℤ)-(sub70 (opposite p) x y d:ℤ) = Box.sub70 p x y d := by
  simp only [sub70,opposite,Box.sub70,part70,part71,part72]
  push_cast
  simp only [negative_nat]
  ring

set_option maxHeartbeats 2200000 in
private theorem balance08 (p : Coeff) (x y d : ℕ) :
    (sub08 p x y d:ℤ)-(sub08 (opposite p) x y d:ℤ) = Box.sub08 p x y d := by
  simp only [sub08,opposite,Box.sub08,part08,part09]
  push_cast
  simp only [negative_nat]
  ring

set_option maxHeartbeats 2200000 in
private theorem balance17 (p : Coeff) (x y d : ℕ) :
    (sub17 p x y d:ℤ)-(sub17 (opposite p) x y d:ℤ) = Box.sub17 p x y d := by
  simp only [sub17,opposite,Box.sub17,part17,part18]
  push_cast
  simp only [negative_nat]
  ring

set_option maxHeartbeats 2200000 in
private theorem balance26 (p : Coeff) (x y d : ℕ) :
    (sub26 p x y d:ℤ)-(sub26 (opposite p) x y d:ℤ) = Box.sub26 p x y d := by
  simp only [sub26,opposite,Box.sub26,part26,part27]
  push_cast
  simp only [negative_nat]
  ring

set_option maxHeartbeats 2200000 in
private theorem balance35 (p : Coeff) (x y d : ℕ) :
    (sub35 p x y d:ℤ)-(sub35 (opposite p) x y d:ℤ) = Box.sub35 p x y d := by
  simp only [sub35,opposite,Box.sub35,part35,part36]
  push_cast
  simp only [negative_nat]
  ring

set_option maxHeartbeats 2200000 in
private theorem balance44 (p : Coeff) (x y d : ℕ) :
    (sub44 p x y d:ℤ)-(sub44 (opposite p) x y d:ℤ) = Box.sub44 p x y d := by
  simp only [sub44,opposite,Box.sub44,part44,part45]
  push_cast
  simp only [negative_nat]
  ring

set_option maxHeartbeats 2200000 in
private theorem balance53 (p : Coeff) (x y d : ℕ) :
    (sub53 p x y d:ℤ)-(sub53 (opposite p) x y d:ℤ) = Box.sub53 p x y d := by
  simp only [sub53,opposite,Box.sub53,part53,part54]
  push_cast
  simp only [negative_nat]
  ring

set_option maxHeartbeats 2200000 in
private theorem balance62 (p : Coeff) (x y d : ℕ) :
    (sub62 p x y d:ℤ)-(sub62 (opposite p) x y d:ℤ) = Box.sub62 p x y d := by
  simp only [sub62,opposite,Box.sub62,part62,part63]
  push_cast
  simp only [negative_nat]
  ring

set_option maxHeartbeats 2200000 in
private theorem balance71 (p : Coeff) (x y d : ℕ) :
    (sub71 p x y d:ℤ)-(sub71 (opposite p) x y d:ℤ) = Box.sub71 p x y d := by
  simp only [sub71,opposite,Box.sub71,part71,part72]
  push_cast
  simp only [negative_nat]
  ring

set_option maxHeartbeats 2200000 in
private theorem balance80 (p : Coeff) (x y d : ℕ) :
    (sub80 p x y d:ℤ)-(sub80 (opposite p) x y d:ℤ) = Box.sub80 p x y d := by
  simp only [sub80,opposite,Box.sub80,part80,part81]
  push_cast
  simp only [negative_nat]
  ring

set_option maxHeartbeats 2200000 in
private theorem balance09 (p : Coeff) (x y d : ℕ) :
    (sub09 p x y d:ℤ)-(sub09 (opposite p) x y d:ℤ) = Box.sub09 p x y d := by
  exact Int.toNat_sub_toNat_neg _

set_option maxHeartbeats 2200000 in
private theorem balance18 (p : Coeff) (x y d : ℕ) :
    (sub18 p x y d:ℤ)-(sub18 (opposite p) x y d:ℤ) = Box.sub18 p x y d := by
  exact Int.toNat_sub_toNat_neg _

set_option maxHeartbeats 2200000 in
private theorem balance27 (p : Coeff) (x y d : ℕ) :
    (sub27 p x y d:ℤ)-(sub27 (opposite p) x y d:ℤ) = Box.sub27 p x y d := by
  exact Int.toNat_sub_toNat_neg _

set_option maxHeartbeats 2200000 in
private theorem balance36 (p : Coeff) (x y d : ℕ) :
    (sub36 p x y d:ℤ)-(sub36 (opposite p) x y d:ℤ) = Box.sub36 p x y d := by
  exact Int.toNat_sub_toNat_neg _

set_option maxHeartbeats 2200000 in
private theorem balance45 (p : Coeff) (x y d : ℕ) :
    (sub45 p x y d:ℤ)-(sub45 (opposite p) x y d:ℤ) = Box.sub45 p x y d := by
  exact Int.toNat_sub_toNat_neg _

set_option maxHeartbeats 2200000 in
private theorem balance54 (p : Coeff) (x y d : ℕ) :
    (sub54 p x y d:ℤ)-(sub54 (opposite p) x y d:ℤ) = Box.sub54 p x y d := by
  exact Int.toNat_sub_toNat_neg _

set_option maxHeartbeats 2200000 in
private theorem balance63 (p : Coeff) (x y d : ℕ) :
    (sub63 p x y d:ℤ)-(sub63 (opposite p) x y d:ℤ) = Box.sub63 p x y d := by
  exact Int.toNat_sub_toNat_neg _

set_option maxHeartbeats 2200000 in
private theorem balance72 (p : Coeff) (x y d : ℕ) :
    (sub72 p x y d:ℤ)-(sub72 (opposite p) x y d:ℤ) = Box.sub72 p x y d := by
  exact Int.toNat_sub_toNat_neg _

set_option maxHeartbeats 2200000 in
private theorem balance81 (p : Coeff) (x y d : ℕ) :
    (sub81 p x y d:ℤ)-(sub81 (opposite p) x y d:ℤ) = Box.sub81 p x y d := by
  exact Int.toNat_sub_toNat_neg _

set_option maxHeartbeats 2200000 in
private theorem balance90 (p : Coeff) (x y d : ℕ) :
    (sub90 p x y d:ℤ)-(sub90 (opposite p) x y d:ℤ) = Box.sub90 p x y d := by
  exact Int.toNat_sub_toNat_neg _

set_option maxHeartbeats 1800000 in
theorem balance (p : Coeff) (x y d : ℕ) :
    child p x y d = Box.child p x y d := by
  simp only [child,Box.child,balance00,balance01,balance10,balance02,balance11,balance20,balance03,balance12,balance21,balance30,balance04,balance13,balance22,balance31,balance40,balance05,balance14,balance23,balance32,balance41,balance50,balance06,balance15,balance24,balance33,balance42,balance51,balance60,balance07,balance16,balance25,balance34,balance43,balance52,balance61,balance70,balance08,balance17,balance26,balance35,balance44,balance53,balance62,balance71,balance80,balance09,balance18,balance27,balance36,balance45,balance54,balance63,balance72,balance81,balance90]

def axis (b : Bool) (x : ℝ) := if b then -x else x

set_option maxHeartbeats 3000000 in
theorem oriented (p : Coeff) (a b : Bool) (x y : ℝ) :
    eval (orient p a b) x y = eval p (axis a x) (axis b y) := by
  cases a <;> cases b <;> simp only [axis,orient,eval,ite_true,ite_false,
    Bool.false_eq_true,Int.cast_neg] <;> ring

end Page.Affine.Rapid
