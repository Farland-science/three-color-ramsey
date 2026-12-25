module

public import AffVerify

@[expose] public section

/-! A common cover for several choices of local exponential comparisons. -/
namespace Page.Affine.Box

abbrev Leaf := ℤ → ℤ → ℤ → Bool

noncomputable def run (leaf : Leaf) : Tree → ℤ → ℤ → ℤ → Bool :=
  Tree.rec (motive:=fun _ => ℤ → ℤ → ℤ → Bool)
    (fun i j r x y d => decide (i=x ∧ j=y ∧ r=d) && leaf i j r)
    (fun _ _ _ _ a b c e x y d =>
      (a (2*x-1) (2*y-1) (2*d) && b (2*x-1) (2*y+1) (2*d)) &&
      (c (2*x+1) (2*y-1) (2*d) && e (2*x+1) (2*y+1) (2*d)))

def Verified (leaf : Leaf) (x y d : ℤ) : Prop := ∃ T, run leaf T x y d = true

end Page.Affine.Box
