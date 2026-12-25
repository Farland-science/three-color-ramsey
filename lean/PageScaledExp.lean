module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! Kernel-computable exponential lower bounds. The input is a signed
integer in units of 10⁻²⁰. The output is a natural number in units of
10⁻⁶⁰. Each squaring rounds downward. -/
open Real
namespace Page.Checked

def expSeed (x : ℤ) : ℕ :=
  ((2^60*10^20+x).toNat * 10^40) / 2^60

def expSquares : ℕ → ℕ → ℕ := Nat.repeat (fun a => a*a/10^60)

def expFloor (x : ℤ) : ℕ := expSquares 60 (expSeed x)

private theorem seed_le (x : ℤ) :
    (expSeed x:ℝ)/10^60 ≤ Real.exp ((x:ℝ)/(10^20*2^60)) := by
  by_cases h : 0 ≤ (2^60*10^20+x:ℤ)
  · have h₁ := Nat.div_mul_le_self ((2^60*10^20+x).toNat * 10^40) (2^60)
    have h₂ := Nat.cast_le (α:=ℝ) |>.mpr h₁
    change ((expSeed x * 2^60 : ℕ) : ℝ) ≤ _ at h₂
    have h₃ := congrArg (fun z : ℤ => (z:ℝ)) (Int.toNat_of_nonneg h)
    rw [Int.cast_natCast] at h₃
    rw [Nat.cast_mul,Nat.cast_mul,h₃] at h₂
    push_cast at h₂
    refine le_trans ?_ (Real.add_one_le_exp _)
    linarith only [h₂]
  · rw [expSeed,Int.toNat_of_nonpos (not_le.mp h).le,zero_mul,Nat.zero_div,
      Nat.cast_zero,zero_div]
    exact (Real.exp_pos _).le

private theorem square_le (a : ℕ) : ((a*a/10^60:ℕ):ℝ)/10^60 ≤ ((a:ℝ)/10^60)^2 := by
  have h := Nat.cast_le (α:=ℝ) |>.mpr (Nat.div_mul_le_self (a*a) (10^60))
  rw [Nat.cast_mul,Nat.cast_mul] at h
  push_cast at h
  linarith only [h]

private theorem squares_le (n a : ℕ) (y : ℝ) (h : (a:ℝ)/10^60 ≤ Real.exp y) :
    (expSquares n a:ℝ)/10^60 ≤ Real.exp (2^n*y) := by
  induction n generalizing a y with
  | zero => simpa [expSquares,Nat.repeat] using h
  | succ n ih =>
    change ((expSquares n a*expSquares n a/10^60:ℕ):ℝ)/10^60 ≤ _
    rw [pow_succ' (2:ℝ) n,mul_assoc,two_mul,Real.exp_add,← sq (Real.exp _)]
    exact (square_le _).trans (pow_le_pow_left₀ (by positivity) (ih a y h) _)

theorem expFloor_le (x : ℤ) : (expFloor x:ℝ)/10^60 ≤ Real.exp ((x:ℝ)/10^20) := by
  have h := squares_le 60 (expSeed x) _ (seed_le x)
  rw [show (2:ℝ)^60*((x:ℝ)/(10^20*2^60)) = (x:ℝ)/10^20 by ring] at h
  exact h

end Page.Checked
