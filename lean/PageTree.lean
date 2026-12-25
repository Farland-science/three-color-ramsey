module

public import PageNat

@[expose] public section

/-! A checked dyadic box cover. Terminal coordinates are supplied
explicitly to keep the kernel arithmetic local. Equality checks bind
every supplied coordinate to its location in the subdivision. -/
namespace Page.Box

inductive Tree where
  | box (x y d : ℤ)
  | split (sw nw se ne : Tree)

def leafTest (p : Coeff) (H x y d : ℤ) : Bool :=
  decide (y+2 < x) || Fast.test p H x y d

noncomputable def check (p : Coeff) (H : ℤ) : Tree → ℤ → ℤ → ℤ → Bool :=
  Tree.rec (motive:=fun _ => ℤ → ℤ → ℤ → Bool)
    (fun i j r x y d => decide (i=x ∧ j=y ∧ r=d) && leafTest p H i j r)
    (fun _ _ _ _ a b c e x y d =>
      (a (2*x-1) (2*y-1) (2*d) && b (2*x-1) (2*y+1) (2*d)) &&
      (c (2*x+1) (2*y-1) (2*d) && e (2*x+1) (2*y+1) (2*d)))

def Certified (p : Coeff) (H x y d : ℤ) : Prop := ∃ T, check p H T x y d = true

theorem merge {p : Coeff} {H : ℤ} (x y d : ℤ)
    (a : Certified p H (2*x-1) (2*y-1) (2*d))
    (b : Certified p H (2*x-1) (2*y+1) (2*d))
    (c : Certified p H (2*x+1) (2*y-1) (2*d))
    (e : Certified p H (2*x+1) (2*y+1) (2*d)) :
    Certified p H x y d := by
  obtain ⟨A,ha⟩ := a
  obtain ⟨B,hb⟩ := b
  obtain ⟨C,hc⟩ := c
  obtain ⟨D,hd⟩ := e
  refine ⟨.split A B C D,?_⟩
  change ((check p H A (2*x-1) (2*y-1) (2*d) && check p H B (2*x-1) (2*y+1) (2*d)) &&
      (check p H C (2*x+1) (2*y-1) (2*d) && check p H D (2*x+1) (2*y+1) (2*d))) = true
  rw [ha,hb,hc,hd]
  rfl

end Page.Box
