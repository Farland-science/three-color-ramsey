module

public import PageTests

@[expose] public section

open Real Finset
noncomputable section
namespace Page.Twin

structure Polynomial where
  tilt : ℝ
  beta : ℝ
  g : ℝ
  C : ℝ
  Q : ℝ → ℝ → ℝ

def buffer (x y : ℝ) := (1/10^11) * Real.exp (0.268*(|x|+|y|))

structure Shape (P : Polynomial) : Prop where
  positive : 0 < P.C
  gp : 0 < P.g
  tp : 0 < P.tilt
  tu : P.tilt ≤ 1
  bp : 0 < P.beta
  bu : P.beta ≤ 1
  formal : Positive (Fin 2) (fun x => P.Q (x 0) (x 1) - P.C)
  growth : ∀ M x y : ℝ, 512 ≤ M → |x| ≤ M → |y| ≤ M → P.Q x y ≤ 100*M^11
  active : ∀ x y : ℝ, |x| ≤ 512 → |y| ≤ 512 →
    P.Q x y ≤ Real.exp (x+P.tilt*y) + buffer x y
  second : ∀ x y : ℝ, |x| ≤ 512 → |y| ≤ 512 →
    P.Q x y ≤ Real.exp (y+P.tilt*x) + buffer x y
  inactive : ∀ x y : ℝ, |x| ≤ 512 → |y| ≤ 512 →
    P.Q x y ≤ P.g*Real.exp (P.beta*(x+y)) + buffer x y

end Page.Twin

-- Generate shared equations once in the defining module.
section
attribute [local simp] Page.Twin.buffer
end
