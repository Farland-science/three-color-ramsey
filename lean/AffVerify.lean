module

public import AffRapid

@[expose] public section

namespace Page.Affine.Box

def fringe (p : Coeff) : ℤ :=
  ((((((max p.c02 0) + ((max p.c20 0) + |p.c03|)) + (|p.c12| + (|p.c21| + |p.c30|))) + (((max p.c04 0) + (|p.c13| + (max p.c22 0))) + (|p.c31| + ((max p.c40 0) + |p.c05|)))) + (((|p.c14| + (|p.c23| + |p.c32|)) + (|p.c41| + (|p.c50| + (max p.c06 0)))) + ((|p.c15| + ((max p.c24 0) + |p.c33|)) + (((max p.c42 0) + |p.c51|) + ((max p.c60 0) + |p.c07|))))) + ((((|p.c16| + (|p.c25| + |p.c34|)) + (|p.c43| + (|p.c52| + |p.c61|))) + ((|p.c70| + ((max p.c08 0) + |p.c17|)) + (((max p.c26 0) + |p.c35|) + ((max p.c44 0) + |p.c53|)))) + ((((max p.c62 0) + (|p.c71| + (max p.c80 0))) + (|p.c09| + (|p.c18| + |p.c27|))) + ((|p.c36| + (|p.c45| + |p.c54|)) + ((|p.c63| + |p.c72|) + (|p.c81| + |p.c90|))))))

def corner (b c z : ℤ) : ℤ := max (|b+c|+z) (|b-c|-z)

def accepts (p : Coeff) (K R : ℤ) (h : Aff) : Bool :=
  decide (corner (R*p.c10-K*h.b) (R*p.c01-K*h.c) (R*p.c11) + R*fringe p < K*h.a-R*p.c00)

def test (p : Coeff) (K x y d : ℤ) : Bool :=
  accepts (Rapid.direct p x y d) (K*d^9) (10^49*(1000*d)) (lines (512*x) (512*y) (1000*d))

end Page.Affine.Box



/-! A checked dyadic box cover. Terminal coordinates are supplied
explicitly to keep the kernel arithmetic local. Equality checks bind
every supplied coordinate to its location in the subdivision. -/
namespace Page.Affine.Box

inductive Tree where
  | box (x y d : ℤ)
  | split (sw nw se ne : Tree)

def leafTest (p : Coeff) (H x y d : ℤ) : Bool :=
  decide (y+2 < x) || test p H x y d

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

end Page.Affine.Box
