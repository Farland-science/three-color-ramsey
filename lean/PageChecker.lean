module

public import PageTree

@[expose] public section

/-! A common cover for several choices of local exponential comparisons. -/
namespace Page.Box

abbrev Leaf := ℤ → ℤ → ℤ → Bool

noncomputable def run (leaf : Leaf) : Tree → ℤ → ℤ → ℤ → Bool :=
  Tree.rec (motive:=fun _ => ℤ → ℤ → ℤ → Bool)
    (fun i j r x y d => decide (i=x ∧ j=y ∧ r=d) && leaf i j r)
    (fun _ _ _ _ a b c e x y d =>
      (a (2*x-1) (2*y-1) (2*d) && b (2*x-1) (2*y+1) (2*d)) &&
      (c (2*x+1) (2*y-1) (2*d) && e (2*x+1) (2*y+1) (2*d)))

def Verified (leaf : Leaf) (x y d : ℤ) : Prop := ∃ T, run leaf T x y d = true

theorem branch {leaf : Leaf} (x y d : ℤ)
    (a : Verified leaf (2*x-1) (2*y-1) (2*d))
    (b : Verified leaf (2*x-1) (2*y+1) (2*d))
    (c : Verified leaf (2*x+1) (2*y-1) (2*d))
    (e : Verified leaf (2*x+1) (2*y+1) (2*d)) :
    Verified leaf x y d := by
  obtain ⟨A,ha⟩ := a
  obtain ⟨B,hb⟩ := b
  obtain ⟨C,hc⟩ := c
  obtain ⟨D,hd⟩ := e
  refine ⟨.split A B C D,?_⟩
  change ((run leaf A (2*x-1) (2*y-1) (2*d) && run leaf B (2*x-1) (2*y+1) (2*d)) &&
      (run leaf C (2*x+1) (2*y-1) (2*d) && run leaf D (2*x+1) (2*y+1) (2*d))) = true
  rw [ha,hb,hc,hd]
  rfl

def sumAff (a b : Aff) : Aff := ⟨a.a+b.a,a.b+b.b,a.c+b.c⟩

def accepts (p : Coeff) (K R : ℤ) (h : Aff) : Bool :=
  decide (|K*h.b-R*p.c10|+|K*h.c-R*p.c01|+R*tail p < K*h.a-R*p.c00)

end Page.Box
