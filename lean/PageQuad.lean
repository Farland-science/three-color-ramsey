module

public import PageData
public import PageExp

@[expose] public section

/-! Fixed-degree Taylor translations for dyadic squares. All arithmetic
in the Boolean verifier is integer arithmetic. -/
namespace Page.Box

def sub00 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  (((((p.c00*_d^7 + p.c01*_sy*_d^6) + (p.c10*_sx*_d^6 + p.c02*_sy^2*_d^5)) + ((p.c11*_sx*_sy*_d^5 + p.c20*_sx^2*_d^5) + (p.c03*_sy^3*_d^4 + (p.c12*_sx*_sy^2*_d^4 + p.c21*_sx^2*_sy*_d^4)))) + (((p.c30*_sx^3*_d^4 + p.c04*_sy^4*_d^3) + (p.c13*_sx*_sy^3*_d^3 + p.c22*_sx^2*_sy^2*_d^3)) + ((p.c31*_sx^3*_sy*_d^3 + p.c40*_sx^4*_d^3) + (p.c05*_sy^5*_d^2 + (p.c14*_sx*_sy^4*_d^2 + p.c23*_sx^2*_sy^3*_d^2))))) + ((((p.c32*_sx^3*_sy^2*_d^2 + p.c41*_sx^4*_sy*_d^2) + (p.c50*_sx^5*_d^2 + p.c06*_sy^6*_d)) + ((p.c15*_sx*_sy^5*_d + p.c24*_sx^2*_sy^4*_d) + (p.c33*_sx^3*_sy^3*_d + (p.c42*_sx^4*_sy^2*_d + p.c51*_sx^5*_sy*_d)))) + (((p.c60*_sx^6*_d + p.c07*_sy^7) + (p.c16*_sx*_sy^6 + p.c25*_sx^2*_sy^5)) + ((p.c34*_sx^3*_sy^4 + p.c43*_sx^4*_sy^3) + (p.c52*_sx^5*_sy^2 + (p.c61*_sx^6*_sy + p.c70*_sx^7))))))

def sub01 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  ((((p.c01*_d^6 + (p.c02*2*_sy*_d^5 + p.c11*_sx*_d^5)) + ((p.c03*3*_sy^2*_d^4 + p.c12*2*_sx*_sy*_d^4) + (p.c21*_sx^2*_d^4 + p.c04*4*_sy^3*_d^3))) + ((p.c13*3*_sx*_sy^2*_d^3 + (p.c22*2*_sx^2*_sy*_d^3 + p.c31*_sx^3*_d^3)) + ((p.c05*5*_sy^4*_d^2 + p.c14*4*_sx*_sy^3*_d^2) + (p.c23*3*_sx^2*_sy^2*_d^2 + p.c32*2*_sx^3*_sy*_d^2)))) + (((p.c41*_sx^4*_d^2 + (p.c06*6*_sy^5*_d + p.c15*5*_sx*_sy^4*_d)) + ((p.c24*4*_sx^2*_sy^3*_d + p.c33*3*_sx^3*_sy^2*_d) + (p.c42*2*_sx^4*_sy*_d + p.c51*_sx^5*_d))) + ((p.c07*7*_sy^6 + (p.c16*6*_sx*_sy^5 + p.c25*5*_sx^2*_sy^4)) + ((p.c34*4*_sx^3*_sy^3 + p.c43*3*_sx^4*_sy^2) + (p.c52*2*_sx^5*_sy + p.c61*_sx^6)))))

def sub10 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  ((((p.c10*_d^6 + (p.c11*_sy*_d^5 + p.c20*2*_sx*_d^5)) + ((p.c12*_sy^2*_d^4 + p.c21*2*_sx*_sy*_d^4) + (p.c30*3*_sx^2*_d^4 + p.c13*_sy^3*_d^3))) + ((p.c22*2*_sx*_sy^2*_d^3 + (p.c31*3*_sx^2*_sy*_d^3 + p.c40*4*_sx^3*_d^3)) + ((p.c14*_sy^4*_d^2 + p.c23*2*_sx*_sy^3*_d^2) + (p.c32*3*_sx^2*_sy^2*_d^2 + p.c41*4*_sx^3*_sy*_d^2)))) + (((p.c50*5*_sx^4*_d^2 + (p.c15*_sy^5*_d + p.c24*2*_sx*_sy^4*_d)) + ((p.c33*3*_sx^2*_sy^3*_d + p.c42*4*_sx^3*_sy^2*_d) + (p.c51*5*_sx^4*_sy*_d + p.c60*6*_sx^5*_d))) + ((p.c16*_sy^6 + (p.c25*2*_sx*_sy^5 + p.c34*3*_sx^2*_sy^4)) + ((p.c43*4*_sx^3*_sy^3 + p.c52*5*_sx^4*_sy^2) + (p.c61*6*_sx^5*_sy + p.c70*7*_sx^6)))))

def sub02 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  ((((p.c02*_d^5 + p.c03*3*_sy*_d^4) + (p.c12*_sx*_d^4 + (p.c04*6*_sy^2*_d^3 + p.c13*3*_sx*_sy*_d^3))) + ((p.c22*_sx^2*_d^3 + p.c05*10*_sy^3*_d^2) + (p.c14*6*_sx*_sy^2*_d^2 + (p.c23*3*_sx^2*_sy*_d^2 + p.c32*_sx^3*_d^2)))) + (((p.c06*15*_sy^4*_d + p.c15*10*_sx*_sy^3*_d) + (p.c24*6*_sx^2*_sy^2*_d + (p.c33*3*_sx^3*_sy*_d + p.c42*_sx^4*_d))) + ((p.c07*21*_sy^5 + (p.c16*15*_sx*_sy^4 + p.c25*10*_sx^2*_sy^3)) + (p.c34*6*_sx^3*_sy^2 + (p.c43*3*_sx^4*_sy + p.c52*_sx^5)))))

def sub11 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  ((((p.c11*_d^5 + p.c12*2*_sy*_d^4) + (p.c21*2*_sx*_d^4 + (p.c13*3*_sy^2*_d^3 + p.c22*4*_sx*_sy*_d^3))) + ((p.c31*3*_sx^2*_d^3 + p.c14*4*_sy^3*_d^2) + (p.c23*6*_sx*_sy^2*_d^2 + (p.c32*6*_sx^2*_sy*_d^2 + p.c41*4*_sx^3*_d^2)))) + (((p.c15*5*_sy^4*_d + p.c24*8*_sx*_sy^3*_d) + (p.c33*9*_sx^2*_sy^2*_d + (p.c42*8*_sx^3*_sy*_d + p.c51*5*_sx^4*_d))) + ((p.c16*6*_sy^5 + (p.c25*10*_sx*_sy^4 + p.c34*12*_sx^2*_sy^3)) + (p.c43*12*_sx^3*_sy^2 + (p.c52*10*_sx^4*_sy + p.c61*6*_sx^5)))))

def sub20 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  ((((p.c20*_d^5 + p.c21*_sy*_d^4) + (p.c30*3*_sx*_d^4 + (p.c22*_sy^2*_d^3 + p.c31*3*_sx*_sy*_d^3))) + ((p.c40*6*_sx^2*_d^3 + p.c23*_sy^3*_d^2) + (p.c32*3*_sx*_sy^2*_d^2 + (p.c41*6*_sx^2*_sy*_d^2 + p.c50*10*_sx^3*_d^2)))) + (((p.c24*_sy^4*_d + p.c33*3*_sx*_sy^3*_d) + (p.c42*6*_sx^2*_sy^2*_d + (p.c51*10*_sx^3*_sy*_d + p.c60*15*_sx^4*_d))) + ((p.c25*_sy^5 + (p.c34*3*_sx*_sy^4 + p.c43*6*_sx^2*_sy^3)) + (p.c52*10*_sx^3*_sy^2 + (p.c61*15*_sx^4*_sy + p.c70*21*_sx^5)))))

def sub03 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  (((p.c03*_d^4 + (p.c04*4*_sy*_d^3 + p.c13*_sx*_d^3)) + ((p.c05*10*_sy^2*_d^2 + p.c14*4*_sx*_sy*_d^2) + (p.c23*_sx^2*_d^2 + p.c06*20*_sy^3*_d))) + (((p.c15*10*_sx*_sy^2*_d + p.c24*4*_sx^2*_sy*_d) + (p.c33*_sx^3*_d + p.c07*35*_sy^4)) + ((p.c16*20*_sx*_sy^3 + p.c25*10*_sx^2*_sy^2) + (p.c34*4*_sx^3*_sy + p.c43*_sx^4))))

def sub12 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  (((p.c12*_d^4 + (p.c13*3*_sy*_d^3 + p.c22*2*_sx*_d^3)) + ((p.c14*6*_sy^2*_d^2 + p.c23*6*_sx*_sy*_d^2) + (p.c32*3*_sx^2*_d^2 + p.c15*10*_sy^3*_d))) + (((p.c24*12*_sx*_sy^2*_d + p.c33*9*_sx^2*_sy*_d) + (p.c42*4*_sx^3*_d + p.c16*15*_sy^4)) + ((p.c25*20*_sx*_sy^3 + p.c34*18*_sx^2*_sy^2) + (p.c43*12*_sx^3*_sy + p.c52*5*_sx^4))))

def sub21 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  (((p.c21*_d^4 + (p.c22*2*_sy*_d^3 + p.c31*3*_sx*_d^3)) + ((p.c23*3*_sy^2*_d^2 + p.c32*6*_sx*_sy*_d^2) + (p.c41*6*_sx^2*_d^2 + p.c24*4*_sy^3*_d))) + (((p.c33*9*_sx*_sy^2*_d + p.c42*12*_sx^2*_sy*_d) + (p.c51*10*_sx^3*_d + p.c25*5*_sy^4)) + ((p.c34*12*_sx*_sy^3 + p.c43*18*_sx^2*_sy^2) + (p.c52*20*_sx^3*_sy + p.c61*15*_sx^4))))

def sub30 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  (((p.c30*_d^4 + (p.c31*_sy*_d^3 + p.c40*4*_sx*_d^3)) + ((p.c32*_sy^2*_d^2 + p.c41*4*_sx*_sy*_d^2) + (p.c50*10*_sx^2*_d^2 + p.c33*_sy^3*_d))) + (((p.c42*4*_sx*_sy^2*_d + p.c51*10*_sx^2*_sy*_d) + (p.c60*20*_sx^3*_d + p.c34*_sy^4)) + ((p.c43*4*_sx*_sy^3 + p.c52*10*_sx^2*_sy^2) + (p.c61*20*_sx^3*_sy + p.c70*35*_sx^4))))

def sub04 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  (((p.c04*_d^3 + p.c05*5*_sy*_d^2) + (p.c14*_sx*_d^2 + (p.c06*15*_sy^2*_d + p.c15*5*_sx*_sy*_d))) + ((p.c24*_sx^2*_d + p.c07*35*_sy^3) + (p.c16*15*_sx*_sy^2 + (p.c25*5*_sx^2*_sy + p.c34*_sx^3))))

def sub13 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  (((p.c13*_d^3 + p.c14*4*_sy*_d^2) + (p.c23*2*_sx*_d^2 + (p.c15*10*_sy^2*_d + p.c24*8*_sx*_sy*_d))) + ((p.c33*3*_sx^2*_d + p.c16*20*_sy^3) + (p.c25*20*_sx*_sy^2 + (p.c34*12*_sx^2*_sy + p.c43*4*_sx^3))))

def sub22 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  (((p.c22*_d^3 + p.c23*3*_sy*_d^2) + (p.c32*3*_sx*_d^2 + (p.c24*6*_sy^2*_d + p.c33*9*_sx*_sy*_d))) + ((p.c42*6*_sx^2*_d + p.c25*10*_sy^3) + (p.c34*18*_sx*_sy^2 + (p.c43*18*_sx^2*_sy + p.c52*10*_sx^3))))

def sub31 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  (((p.c31*_d^3 + p.c32*2*_sy*_d^2) + (p.c41*4*_sx*_d^2 + (p.c33*3*_sy^2*_d + p.c42*8*_sx*_sy*_d))) + ((p.c51*10*_sx^2*_d + p.c34*4*_sy^3) + (p.c43*12*_sx*_sy^2 + (p.c52*20*_sx^2*_sy + p.c61*20*_sx^3))))

def sub40 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  (((p.c40*_d^3 + p.c41*_sy*_d^2) + (p.c50*5*_sx*_d^2 + (p.c42*_sy^2*_d + p.c51*5*_sx*_sy*_d))) + ((p.c60*15*_sx^2*_d + p.c43*_sy^3) + (p.c52*5*_sx*_sy^2 + (p.c61*15*_sx^2*_sy + p.c70*35*_sx^3))))

def sub05 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  ((p.c05*_d^2 + (p.c06*6*_sy*_d + p.c15*_sx*_d)) + (p.c07*21*_sy^2 + (p.c16*6*_sx*_sy + p.c25*_sx^2)))

def sub14 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  ((p.c14*_d^2 + (p.c15*5*_sy*_d + p.c24*2*_sx*_d)) + (p.c16*15*_sy^2 + (p.c25*10*_sx*_sy + p.c34*3*_sx^2)))

def sub23 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  ((p.c23*_d^2 + (p.c24*4*_sy*_d + p.c33*3*_sx*_d)) + (p.c25*10*_sy^2 + (p.c34*12*_sx*_sy + p.c43*6*_sx^2)))

def sub32 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  ((p.c32*_d^2 + (p.c33*3*_sy*_d + p.c42*4*_sx*_d)) + (p.c34*6*_sy^2 + (p.c43*12*_sx*_sy + p.c52*10*_sx^2)))

def sub41 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  ((p.c41*_d^2 + (p.c42*2*_sy*_d + p.c51*5*_sx*_d)) + (p.c43*3*_sy^2 + (p.c52*10*_sx*_sy + p.c61*15*_sx^2)))

def sub50 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  ((p.c50*_d^2 + (p.c51*_sy*_d + p.c60*6*_sx*_d)) + (p.c52*_sy^2 + (p.c61*6*_sx*_sy + p.c70*21*_sx^2)))

def sub06 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  (p.c06*_d + (p.c07*7*_sy + p.c16*_sx))

def sub15 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  (p.c15*_d + (p.c16*6*_sy + p.c25*2*_sx))

def sub24 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  (p.c24*_d + (p.c25*5*_sy + p.c34*3*_sx))

def sub33 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  (p.c33*_d + (p.c34*4*_sy + p.c43*4*_sx))

def sub42 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  (p.c42*_d + (p.c43*3*_sy + p.c52*5*_sx))

def sub51 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  (p.c51*_d + (p.c52*2*_sy + p.c61*6*_sx))

def sub60 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  (p.c60*_d + (p.c61*_sy + p.c70*7*_sx))

def sub07 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  p.c07

def sub16 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  p.c16

def sub25 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  p.c25

def sub34 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  p.c34

def sub43 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  p.c43

def sub52 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  p.c52

def sub61 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  p.c61

def sub70 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  p.c70

def child (p : Coeff) (sx sy d : ℤ) : Coeff :=
  ⟨sub00 p sx sy d,
   sub01 p sx sy d,
   sub10 p sx sy d,
   sub02 p sx sy d,
   sub11 p sx sy d,
   sub20 p sx sy d,
   sub03 p sx sy d,
   sub12 p sx sy d,
   sub21 p sx sy d,
   sub30 p sx sy d,
   sub04 p sx sy d,
   sub13 p sx sy d,
   sub22 p sx sy d,
   sub31 p sx sy d,
   sub40 p sx sy d,
   sub05 p sx sy d,
   sub14 p sx sy d,
   sub23 p sx sy d,
   sub32 p sx sy d,
   sub41 p sx sy d,
   sub50 p sx sy d,
   sub06 p sx sy d,
   sub15 p sx sy d,
   sub24 p sx sy d,
   sub33 p sx sy d,
   sub42 p sx sy d,
   sub51 p sx sy d,
   sub60 p sx sy d,
   sub07 p sx sy d,
   sub16 p sx sy d,
   sub25 p sx sy d,
   sub34 p sx sy d,
   sub43 p sx sy d,
   sub52 p sx sy d,
   sub61 p sx sy d,
   sub70 p sx sy d⟩

def tail (p : Coeff) : ℤ :=
  (((((|p.c02| + |p.c11|) + (|p.c20| + |p.c03|)) + ((|p.c12| + |p.c21|) + (|p.c30| + |p.c04|))) + (((|p.c13| + |p.c22|) + (|p.c31| + |p.c40|)) + ((|p.c05| + |p.c14|) + (|p.c23| + |p.c32|)))) + ((((|p.c41| + |p.c50|) + (|p.c06| + |p.c15|)) + ((|p.c24| + |p.c33|) + (|p.c42| + |p.c51|))) + (((|p.c60| + |p.c07|) + (|p.c16| + |p.c25|)) + ((|p.c34| + |p.c43|) + (|p.c52| + (|p.c61| + |p.c70|))))))

structure Aff where
  a : ℤ
  b : ℤ
  c : ℤ

def rounded (a D : ℤ) : ℤ := expFloor (a*10^16/D)

def supportLine (x y D α β w : ℤ) : Aff :=
  let z := α*x+β*y
  let r := (|α|+|β|)*512
  if D < r then ⟨rounded (z-r) D*w*D,0,0⟩
  else
    let v := rounded z D*w
    ⟨v*D,v*α*512,v*β*512⟩

def lines (x y D : ℤ) : Aff :=
  let f := supportLine x y D 1000 606 1000000000
  let g := supportLine x y D (-247) 0 37000
  let h := supportLine x y D (-247) 1380 300
  ⟨f.a+g.a+h.a,f.b+g.b+h.b,f.c+g.c+h.c⟩

def fits (p : Coeff) (K : ℤ) (x y d : ℤ) : Bool :=
  let h := lines x y (1000*d)
  let R := 10^49*(1000*d)
  decide (|K*h.b-R*p.c10|+|K*h.c-R*p.c01|+R*tail p < K*h.a-R*p.c00)

end Page.Box

-- Generate the shared translation equations once before separate proof branches.
section
attribute [local simp] Page.Box.sub00 Page.Box.sub01 Page.Box.sub10 Page.Box.sub02
  Page.Box.sub11 Page.Box.sub20 Page.Box.sub03 Page.Box.sub12
  Page.Box.sub21 Page.Box.sub30 Page.Box.sub04 Page.Box.sub13
  Page.Box.sub22 Page.Box.sub31 Page.Box.sub40 Page.Box.sub05
  Page.Box.sub14 Page.Box.sub23 Page.Box.sub32 Page.Box.sub41
  Page.Box.sub50 Page.Box.sub06 Page.Box.sub15 Page.Box.sub24
  Page.Box.sub33 Page.Box.sub42 Page.Box.sub51 Page.Box.sub60
  Page.Box.child
end
