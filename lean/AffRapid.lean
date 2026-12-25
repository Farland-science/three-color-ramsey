module

public import AffQuad

@[expose] public section

namespace Page.Affine.Rapid
open Page.Affine.Box

def orient (p : Coeff) (a b : Bool) : Coeff :=
  ⟨p.c00,
   (if b then -p.c01 else p.c01),
   (if a then -p.c10 else p.c10),
   p.c02,
   (if b then -(if a then -p.c11 else p.c11) else (if a then -p.c11 else p.c11)),
   p.c20,
   (if b then -p.c03 else p.c03),
   (if a then -p.c12 else p.c12),
   (if b then -p.c21 else p.c21),
   (if a then -p.c30 else p.c30),
   p.c04,
   (if b then -(if a then -p.c13 else p.c13) else (if a then -p.c13 else p.c13)),
   p.c22,
   (if b then -(if a then -p.c31 else p.c31) else (if a then -p.c31 else p.c31)),
   p.c40,
   (if b then -p.c05 else p.c05),
   (if a then -p.c14 else p.c14),
   (if b then -p.c23 else p.c23),
   (if a then -p.c32 else p.c32),
   (if b then -p.c41 else p.c41),
   (if a then -p.c50 else p.c50),
   p.c06,
   (if b then -(if a then -p.c15 else p.c15) else (if a then -p.c15 else p.c15)),
   p.c24,
   (if b then -(if a then -p.c33 else p.c33) else (if a then -p.c33 else p.c33)),
   p.c42,
   (if b then -(if a then -p.c51 else p.c51) else (if a then -p.c51 else p.c51)),
   p.c60,
   (if b then -p.c07 else p.c07),
   (if a then -p.c16 else p.c16),
   (if b then -p.c25 else p.c25),
   (if a then -p.c34 else p.c34),
   (if b then -p.c43 else p.c43),
   (if a then -p.c52 else p.c52),
   (if b then -p.c61 else p.c61),
   (if a then -p.c70 else p.c70),
   p.c08,
   (if b then -(if a then -p.c17 else p.c17) else (if a then -p.c17 else p.c17)),
   p.c26,
   (if b then -(if a then -p.c35 else p.c35) else (if a then -p.c35 else p.c35)),
   p.c44,
   (if b then -(if a then -p.c53 else p.c53) else (if a then -p.c53 else p.c53)),
   p.c62,
   (if b then -(if a then -p.c71 else p.c71) else (if a then -p.c71 else p.c71)),
   p.c80,
   (if b then -p.c09 else p.c09),
   (if a then -p.c18 else p.c18),
   (if b then -p.c27 else p.c27),
   (if a then -p.c36 else p.c36),
   (if b then -p.c45 else p.c45),
   (if a then -p.c54 else p.c54),
   (if b then -p.c63 else p.c63),
   (if a then -p.c72 else p.c72),
   (if b then -p.c81 else p.c81),
   (if a then -p.c90 else p.c90)⟩

def part00 (p : Coeff) (_sx _d : ℕ) : ℕ :=
  p.c00.toNat*_d^9 + p.c10.toNat*_sx*_d^8 + p.c20.toNat*_sx^2*_d^7 + p.c30.toNat*_sx^3*_d^6 + p.c40.toNat*_sx^4*_d^5 + p.c50.toNat*_sx^5*_d^4 + p.c60.toNat*_sx^6*_d^3 + p.c70.toNat*_sx^7*_d^2 + p.c80.toNat*_sx^8*_d + p.c90.toNat*_sx^9

def part01 (p : Coeff) (_sx _d : ℕ) : ℕ :=
  p.c01.toNat*_d^8 + p.c11.toNat*_sx*_d^7 + p.c21.toNat*_sx^2*_d^6 + p.c31.toNat*_sx^3*_d^5 + p.c41.toNat*_sx^4*_d^4 + p.c51.toNat*_sx^5*_d^3 + p.c61.toNat*_sx^6*_d^2 + p.c71.toNat*_sx^7*_d + p.c81.toNat*_sx^8

def part10 (p : Coeff) (_sx _d : ℕ) : ℕ :=
  p.c10.toNat*_d^8 + p.c20.toNat*2*_sx*_d^7 + p.c30.toNat*3*_sx^2*_d^6 + p.c40.toNat*4*_sx^3*_d^5 + p.c50.toNat*5*_sx^4*_d^4 + p.c60.toNat*6*_sx^5*_d^3 + p.c70.toNat*7*_sx^6*_d^2 + p.c80.toNat*8*_sx^7*_d + p.c90.toNat*9*_sx^8

def part02 (p : Coeff) (_sx _d : ℕ) : ℕ :=
  p.c02.toNat*_d^7 + p.c12.toNat*_sx*_d^6 + p.c22.toNat*_sx^2*_d^5 + p.c32.toNat*_sx^3*_d^4 + p.c42.toNat*_sx^4*_d^3 + p.c52.toNat*_sx^5*_d^2 + p.c62.toNat*_sx^6*_d + p.c72.toNat*_sx^7

def part11 (p : Coeff) (_sx _d : ℕ) : ℕ :=
  p.c11.toNat*_d^7 + p.c21.toNat*2*_sx*_d^6 + p.c31.toNat*3*_sx^2*_d^5 + p.c41.toNat*4*_sx^3*_d^4 + p.c51.toNat*5*_sx^4*_d^3 + p.c61.toNat*6*_sx^5*_d^2 + p.c71.toNat*7*_sx^6*_d + p.c81.toNat*8*_sx^7

def part20 (p : Coeff) (_sx _d : ℕ) : ℕ :=
  p.c20.toNat*_d^7 + p.c30.toNat*3*_sx*_d^6 + p.c40.toNat*6*_sx^2*_d^5 + p.c50.toNat*10*_sx^3*_d^4 + p.c60.toNat*15*_sx^4*_d^3 + p.c70.toNat*21*_sx^5*_d^2 + p.c80.toNat*28*_sx^6*_d + p.c90.toNat*36*_sx^7

def part03 (p : Coeff) (_sx _d : ℕ) : ℕ :=
  p.c03.toNat*_d^6 + p.c13.toNat*_sx*_d^5 + p.c23.toNat*_sx^2*_d^4 + p.c33.toNat*_sx^3*_d^3 + p.c43.toNat*_sx^4*_d^2 + p.c53.toNat*_sx^5*_d + p.c63.toNat*_sx^6

def part12 (p : Coeff) (_sx _d : ℕ) : ℕ :=
  p.c12.toNat*_d^6 + p.c22.toNat*2*_sx*_d^5 + p.c32.toNat*3*_sx^2*_d^4 + p.c42.toNat*4*_sx^3*_d^3 + p.c52.toNat*5*_sx^4*_d^2 + p.c62.toNat*6*_sx^5*_d + p.c72.toNat*7*_sx^6

def part21 (p : Coeff) (_sx _d : ℕ) : ℕ :=
  p.c21.toNat*_d^6 + p.c31.toNat*3*_sx*_d^5 + p.c41.toNat*6*_sx^2*_d^4 + p.c51.toNat*10*_sx^3*_d^3 + p.c61.toNat*15*_sx^4*_d^2 + p.c71.toNat*21*_sx^5*_d + p.c81.toNat*28*_sx^6

def part30 (p : Coeff) (_sx _d : ℕ) : ℕ :=
  p.c30.toNat*_d^6 + p.c40.toNat*4*_sx*_d^5 + p.c50.toNat*10*_sx^2*_d^4 + p.c60.toNat*20*_sx^3*_d^3 + p.c70.toNat*35*_sx^4*_d^2 + p.c80.toNat*56*_sx^5*_d + p.c90.toNat*84*_sx^6

def part04 (p : Coeff) (_sx _d : ℕ) : ℕ :=
  p.c04.toNat*_d^5 + p.c14.toNat*_sx*_d^4 + p.c24.toNat*_sx^2*_d^3 + p.c34.toNat*_sx^3*_d^2 + p.c44.toNat*_sx^4*_d + p.c54.toNat*_sx^5

def part13 (p : Coeff) (_sx _d : ℕ) : ℕ :=
  p.c13.toNat*_d^5 + p.c23.toNat*2*_sx*_d^4 + p.c33.toNat*3*_sx^2*_d^3 + p.c43.toNat*4*_sx^3*_d^2 + p.c53.toNat*5*_sx^4*_d + p.c63.toNat*6*_sx^5

def part22 (p : Coeff) (_sx _d : ℕ) : ℕ :=
  p.c22.toNat*_d^5 + p.c32.toNat*3*_sx*_d^4 + p.c42.toNat*6*_sx^2*_d^3 + p.c52.toNat*10*_sx^3*_d^2 + p.c62.toNat*15*_sx^4*_d + p.c72.toNat*21*_sx^5

def part31 (p : Coeff) (_sx _d : ℕ) : ℕ :=
  p.c31.toNat*_d^5 + p.c41.toNat*4*_sx*_d^4 + p.c51.toNat*10*_sx^2*_d^3 + p.c61.toNat*20*_sx^3*_d^2 + p.c71.toNat*35*_sx^4*_d + p.c81.toNat*56*_sx^5

def part40 (p : Coeff) (_sx _d : ℕ) : ℕ :=
  p.c40.toNat*_d^5 + p.c50.toNat*5*_sx*_d^4 + p.c60.toNat*15*_sx^2*_d^3 + p.c70.toNat*35*_sx^3*_d^2 + p.c80.toNat*70*_sx^4*_d + p.c90.toNat*126*_sx^5

def part05 (p : Coeff) (_sx _d : ℕ) : ℕ :=
  p.c05.toNat*_d^4 + p.c15.toNat*_sx*_d^3 + p.c25.toNat*_sx^2*_d^2 + p.c35.toNat*_sx^3*_d + p.c45.toNat*_sx^4

def part14 (p : Coeff) (_sx _d : ℕ) : ℕ :=
  p.c14.toNat*_d^4 + p.c24.toNat*2*_sx*_d^3 + p.c34.toNat*3*_sx^2*_d^2 + p.c44.toNat*4*_sx^3*_d + p.c54.toNat*5*_sx^4

def part23 (p : Coeff) (_sx _d : ℕ) : ℕ :=
  p.c23.toNat*_d^4 + p.c33.toNat*3*_sx*_d^3 + p.c43.toNat*6*_sx^2*_d^2 + p.c53.toNat*10*_sx^3*_d + p.c63.toNat*15*_sx^4

def part32 (p : Coeff) (_sx _d : ℕ) : ℕ :=
  p.c32.toNat*_d^4 + p.c42.toNat*4*_sx*_d^3 + p.c52.toNat*10*_sx^2*_d^2 + p.c62.toNat*20*_sx^3*_d + p.c72.toNat*35*_sx^4

def part41 (p : Coeff) (_sx _d : ℕ) : ℕ :=
  p.c41.toNat*_d^4 + p.c51.toNat*5*_sx*_d^3 + p.c61.toNat*15*_sx^2*_d^2 + p.c71.toNat*35*_sx^3*_d + p.c81.toNat*70*_sx^4

def part50 (p : Coeff) (_sx _d : ℕ) : ℕ :=
  p.c50.toNat*_d^4 + p.c60.toNat*6*_sx*_d^3 + p.c70.toNat*21*_sx^2*_d^2 + p.c80.toNat*56*_sx^3*_d + p.c90.toNat*126*_sx^4

def part06 (p : Coeff) (_sx _d : ℕ) : ℕ :=
  p.c06.toNat*_d^3 + p.c16.toNat*_sx*_d^2 + p.c26.toNat*_sx^2*_d + p.c36.toNat*_sx^3

def part15 (p : Coeff) (_sx _d : ℕ) : ℕ :=
  p.c15.toNat*_d^3 + p.c25.toNat*2*_sx*_d^2 + p.c35.toNat*3*_sx^2*_d + p.c45.toNat*4*_sx^3

def part24 (p : Coeff) (_sx _d : ℕ) : ℕ :=
  p.c24.toNat*_d^3 + p.c34.toNat*3*_sx*_d^2 + p.c44.toNat*6*_sx^2*_d + p.c54.toNat*10*_sx^3

def part33 (p : Coeff) (_sx _d : ℕ) : ℕ :=
  p.c33.toNat*_d^3 + p.c43.toNat*4*_sx*_d^2 + p.c53.toNat*10*_sx^2*_d + p.c63.toNat*20*_sx^3

def part42 (p : Coeff) (_sx _d : ℕ) : ℕ :=
  p.c42.toNat*_d^3 + p.c52.toNat*5*_sx*_d^2 + p.c62.toNat*15*_sx^2*_d + p.c72.toNat*35*_sx^3

def part51 (p : Coeff) (_sx _d : ℕ) : ℕ :=
  p.c51.toNat*_d^3 + p.c61.toNat*6*_sx*_d^2 + p.c71.toNat*21*_sx^2*_d + p.c81.toNat*56*_sx^3

def part60 (p : Coeff) (_sx _d : ℕ) : ℕ :=
  p.c60.toNat*_d^3 + p.c70.toNat*7*_sx*_d^2 + p.c80.toNat*28*_sx^2*_d + p.c90.toNat*84*_sx^3

def part07 (p : Coeff) (_sx _d : ℕ) : ℕ :=
  p.c07.toNat*_d^2 + p.c17.toNat*_sx*_d + p.c27.toNat*_sx^2

def part16 (p : Coeff) (_sx _d : ℕ) : ℕ :=
  p.c16.toNat*_d^2 + p.c26.toNat*2*_sx*_d + p.c36.toNat*3*_sx^2

def part25 (p : Coeff) (_sx _d : ℕ) : ℕ :=
  p.c25.toNat*_d^2 + p.c35.toNat*3*_sx*_d + p.c45.toNat*6*_sx^2

def part34 (p : Coeff) (_sx _d : ℕ) : ℕ :=
  p.c34.toNat*_d^2 + p.c44.toNat*4*_sx*_d + p.c54.toNat*10*_sx^2

def part43 (p : Coeff) (_sx _d : ℕ) : ℕ :=
  p.c43.toNat*_d^2 + p.c53.toNat*5*_sx*_d + p.c63.toNat*15*_sx^2

def part52 (p : Coeff) (_sx _d : ℕ) : ℕ :=
  p.c52.toNat*_d^2 + p.c62.toNat*6*_sx*_d + p.c72.toNat*21*_sx^2

def part61 (p : Coeff) (_sx _d : ℕ) : ℕ :=
  p.c61.toNat*_d^2 + p.c71.toNat*7*_sx*_d + p.c81.toNat*28*_sx^2

def part70 (p : Coeff) (_sx _d : ℕ) : ℕ :=
  p.c70.toNat*_d^2 + p.c80.toNat*8*_sx*_d + p.c90.toNat*36*_sx^2

def part08 (p : Coeff) (_sx _d : ℕ) : ℕ :=
  p.c08.toNat*_d + p.c18.toNat*_sx

def part17 (p : Coeff) (_sx _d : ℕ) : ℕ :=
  p.c17.toNat*_d + p.c27.toNat*2*_sx

def part26 (p : Coeff) (_sx _d : ℕ) : ℕ :=
  p.c26.toNat*_d + p.c36.toNat*3*_sx

def part35 (p : Coeff) (_sx _d : ℕ) : ℕ :=
  p.c35.toNat*_d + p.c45.toNat*4*_sx

def part44 (p : Coeff) (_sx _d : ℕ) : ℕ :=
  p.c44.toNat*_d + p.c54.toNat*5*_sx

def part53 (p : Coeff) (_sx _d : ℕ) : ℕ :=
  p.c53.toNat*_d + p.c63.toNat*6*_sx

def part62 (p : Coeff) (_sx _d : ℕ) : ℕ :=
  p.c62.toNat*_d + p.c72.toNat*7*_sx

def part71 (p : Coeff) (_sx _d : ℕ) : ℕ :=
  p.c71.toNat*_d + p.c81.toNat*8*_sx

def part80 (p : Coeff) (_sx _d : ℕ) : ℕ :=
  p.c80.toNat*_d + p.c90.toNat*9*_sx

def part09 (p : Coeff) (_sx _d : ℕ) : ℕ :=
  p.c09.toNat

def part18 (p : Coeff) (_sx _d : ℕ) : ℕ :=
  p.c18.toNat

def part27 (p : Coeff) (_sx _d : ℕ) : ℕ :=
  p.c27.toNat

def part36 (p : Coeff) (_sx _d : ℕ) : ℕ :=
  p.c36.toNat

def part45 (p : Coeff) (_sx _d : ℕ) : ℕ :=
  p.c45.toNat

def part54 (p : Coeff) (_sx _d : ℕ) : ℕ :=
  p.c54.toNat

def part63 (p : Coeff) (_sx _d : ℕ) : ℕ :=
  p.c63.toNat

def part72 (p : Coeff) (_sx _d : ℕ) : ℕ :=
  p.c72.toNat

def part81 (p : Coeff) (_sx _d : ℕ) : ℕ :=
  p.c81.toNat

def part90 (p : Coeff) (_sx _d : ℕ) : ℕ :=
  p.c90.toNat

def sub00 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  (part00 p _sx _d) + (part01 p _sx _d)*_sy + (part02 p _sx _d)*_sy^2 + (part03 p _sx _d)*_sy^3 + (part04 p _sx _d)*_sy^4 + (part05 p _sx _d)*_sy^5 + (part06 p _sx _d)*_sy^6 + (part07 p _sx _d)*_sy^7 + (part08 p _sx _d)*_sy^8 + (part09 p _sx _d)*_sy^9

def sub01 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  (part01 p _sx _d) + (part02 p _sx _d)*2*_sy + (part03 p _sx _d)*3*_sy^2 + (part04 p _sx _d)*4*_sy^3 + (part05 p _sx _d)*5*_sy^4 + (part06 p _sx _d)*6*_sy^5 + (part07 p _sx _d)*7*_sy^6 + (part08 p _sx _d)*8*_sy^7 + (part09 p _sx _d)*9*_sy^8

def sub10 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  (part10 p _sx _d) + (part11 p _sx _d)*_sy + (part12 p _sx _d)*_sy^2 + (part13 p _sx _d)*_sy^3 + (part14 p _sx _d)*_sy^4 + (part15 p _sx _d)*_sy^5 + (part16 p _sx _d)*_sy^6 + (part17 p _sx _d)*_sy^7 + (part18 p _sx _d)*_sy^8

def sub02 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  (part02 p _sx _d) + (part03 p _sx _d)*3*_sy + (part04 p _sx _d)*6*_sy^2 + (part05 p _sx _d)*10*_sy^3 + (part06 p _sx _d)*15*_sy^4 + (part07 p _sx _d)*21*_sy^5 + (part08 p _sx _d)*28*_sy^6 + (part09 p _sx _d)*36*_sy^7

def sub11 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  (part11 p _sx _d) + (part12 p _sx _d)*2*_sy + (part13 p _sx _d)*3*_sy^2 + (part14 p _sx _d)*4*_sy^3 + (part15 p _sx _d)*5*_sy^4 + (part16 p _sx _d)*6*_sy^5 + (part17 p _sx _d)*7*_sy^6 + (part18 p _sx _d)*8*_sy^7

def sub20 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  (part20 p _sx _d) + (part21 p _sx _d)*_sy + (part22 p _sx _d)*_sy^2 + (part23 p _sx _d)*_sy^3 + (part24 p _sx _d)*_sy^4 + (part25 p _sx _d)*_sy^5 + (part26 p _sx _d)*_sy^6 + (part27 p _sx _d)*_sy^7

def sub03 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  (part03 p _sx _d) + (part04 p _sx _d)*4*_sy + (part05 p _sx _d)*10*_sy^2 + (part06 p _sx _d)*20*_sy^3 + (part07 p _sx _d)*35*_sy^4 + (part08 p _sx _d)*56*_sy^5 + (part09 p _sx _d)*84*_sy^6

def sub12 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  (part12 p _sx _d) + (part13 p _sx _d)*3*_sy + (part14 p _sx _d)*6*_sy^2 + (part15 p _sx _d)*10*_sy^3 + (part16 p _sx _d)*15*_sy^4 + (part17 p _sx _d)*21*_sy^5 + (part18 p _sx _d)*28*_sy^6

def sub21 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  (part21 p _sx _d) + (part22 p _sx _d)*2*_sy + (part23 p _sx _d)*3*_sy^2 + (part24 p _sx _d)*4*_sy^3 + (part25 p _sx _d)*5*_sy^4 + (part26 p _sx _d)*6*_sy^5 + (part27 p _sx _d)*7*_sy^6

def sub30 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  (part30 p _sx _d) + (part31 p _sx _d)*_sy + (part32 p _sx _d)*_sy^2 + (part33 p _sx _d)*_sy^3 + (part34 p _sx _d)*_sy^4 + (part35 p _sx _d)*_sy^5 + (part36 p _sx _d)*_sy^6

def sub04 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  (part04 p _sx _d) + (part05 p _sx _d)*5*_sy + (part06 p _sx _d)*15*_sy^2 + (part07 p _sx _d)*35*_sy^3 + (part08 p _sx _d)*70*_sy^4 + (part09 p _sx _d)*126*_sy^5

def sub13 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  (part13 p _sx _d) + (part14 p _sx _d)*4*_sy + (part15 p _sx _d)*10*_sy^2 + (part16 p _sx _d)*20*_sy^3 + (part17 p _sx _d)*35*_sy^4 + (part18 p _sx _d)*56*_sy^5

def sub22 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  (part22 p _sx _d) + (part23 p _sx _d)*3*_sy + (part24 p _sx _d)*6*_sy^2 + (part25 p _sx _d)*10*_sy^3 + (part26 p _sx _d)*15*_sy^4 + (part27 p _sx _d)*21*_sy^5

def sub31 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  (part31 p _sx _d) + (part32 p _sx _d)*2*_sy + (part33 p _sx _d)*3*_sy^2 + (part34 p _sx _d)*4*_sy^3 + (part35 p _sx _d)*5*_sy^4 + (part36 p _sx _d)*6*_sy^5

def sub40 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  (part40 p _sx _d) + (part41 p _sx _d)*_sy + (part42 p _sx _d)*_sy^2 + (part43 p _sx _d)*_sy^3 + (part44 p _sx _d)*_sy^4 + (part45 p _sx _d)*_sy^5

def sub05 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  (part05 p _sx _d) + (part06 p _sx _d)*6*_sy + (part07 p _sx _d)*21*_sy^2 + (part08 p _sx _d)*56*_sy^3 + (part09 p _sx _d)*126*_sy^4

def sub14 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  (part14 p _sx _d) + (part15 p _sx _d)*5*_sy + (part16 p _sx _d)*15*_sy^2 + (part17 p _sx _d)*35*_sy^3 + (part18 p _sx _d)*70*_sy^4

def sub23 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  (part23 p _sx _d) + (part24 p _sx _d)*4*_sy + (part25 p _sx _d)*10*_sy^2 + (part26 p _sx _d)*20*_sy^3 + (part27 p _sx _d)*35*_sy^4

def sub32 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  (part32 p _sx _d) + (part33 p _sx _d)*3*_sy + (part34 p _sx _d)*6*_sy^2 + (part35 p _sx _d)*10*_sy^3 + (part36 p _sx _d)*15*_sy^4

def sub41 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  (part41 p _sx _d) + (part42 p _sx _d)*2*_sy + (part43 p _sx _d)*3*_sy^2 + (part44 p _sx _d)*4*_sy^3 + (part45 p _sx _d)*5*_sy^4

def sub50 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  (part50 p _sx _d) + (part51 p _sx _d)*_sy + (part52 p _sx _d)*_sy^2 + (part53 p _sx _d)*_sy^3 + (part54 p _sx _d)*_sy^4

def sub06 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  (part06 p _sx _d) + (part07 p _sx _d)*7*_sy + (part08 p _sx _d)*28*_sy^2 + (part09 p _sx _d)*84*_sy^3

def sub15 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  (part15 p _sx _d) + (part16 p _sx _d)*6*_sy + (part17 p _sx _d)*21*_sy^2 + (part18 p _sx _d)*56*_sy^3

def sub24 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  (part24 p _sx _d) + (part25 p _sx _d)*5*_sy + (part26 p _sx _d)*15*_sy^2 + (part27 p _sx _d)*35*_sy^3

def sub33 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  (part33 p _sx _d) + (part34 p _sx _d)*4*_sy + (part35 p _sx _d)*10*_sy^2 + (part36 p _sx _d)*20*_sy^3

def sub42 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  (part42 p _sx _d) + (part43 p _sx _d)*3*_sy + (part44 p _sx _d)*6*_sy^2 + (part45 p _sx _d)*10*_sy^3

def sub51 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  (part51 p _sx _d) + (part52 p _sx _d)*2*_sy + (part53 p _sx _d)*3*_sy^2 + (part54 p _sx _d)*4*_sy^3

def sub60 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  (part60 p _sx _d) + (part61 p _sx _d)*_sy + (part62 p _sx _d)*_sy^2 + (part63 p _sx _d)*_sy^3

def sub07 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  (part07 p _sx _d) + (part08 p _sx _d)*8*_sy + (part09 p _sx _d)*36*_sy^2

def sub16 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  (part16 p _sx _d) + (part17 p _sx _d)*7*_sy + (part18 p _sx _d)*28*_sy^2

def sub25 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  (part25 p _sx _d) + (part26 p _sx _d)*6*_sy + (part27 p _sx _d)*21*_sy^2

def sub34 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  (part34 p _sx _d) + (part35 p _sx _d)*5*_sy + (part36 p _sx _d)*15*_sy^2

def sub43 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  (part43 p _sx _d) + (part44 p _sx _d)*4*_sy + (part45 p _sx _d)*10*_sy^2

def sub52 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  (part52 p _sx _d) + (part53 p _sx _d)*3*_sy + (part54 p _sx _d)*6*_sy^2

def sub61 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  (part61 p _sx _d) + (part62 p _sx _d)*2*_sy + (part63 p _sx _d)*3*_sy^2

def sub70 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  (part70 p _sx _d) + (part71 p _sx _d)*_sy + (part72 p _sx _d)*_sy^2

def sub08 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  (part08 p _sx _d) + (part09 p _sx _d)*9*_sy

def sub17 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  (part17 p _sx _d) + (part18 p _sx _d)*8*_sy

def sub26 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  (part26 p _sx _d) + (part27 p _sx _d)*7*_sy

def sub35 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  (part35 p _sx _d) + (part36 p _sx _d)*6*_sy

def sub44 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  (part44 p _sx _d) + (part45 p _sx _d)*5*_sy

def sub53 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  (part53 p _sx _d) + (part54 p _sx _d)*4*_sy

def sub62 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  (part62 p _sx _d) + (part63 p _sx _d)*3*_sy

def sub71 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  (part71 p _sx _d) + (part72 p _sx _d)*2*_sy

def sub80 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  (part80 p _sx _d) + (part81 p _sx _d)*_sy

def sub09 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  (part09 p _sx _d)

def sub18 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  (part18 p _sx _d)

def sub27 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  (part27 p _sx _d)

def sub36 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  (part36 p _sx _d)

def sub45 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  (part45 p _sx _d)

def sub54 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  (part54 p _sx _d)

def sub63 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  (part63 p _sx _d)

def sub72 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  (part72 p _sx _d)

def sub81 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  (part81 p _sx _d)

def sub90 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  (part90 p _sx _d)

def opposite (p : Coeff) : Coeff :=
  ⟨-p.c00,
   -p.c01,
   -p.c10,
   -p.c02,
   -p.c11,
   -p.c20,
   -p.c03,
   -p.c12,
   -p.c21,
   -p.c30,
   -p.c04,
   -p.c13,
   -p.c22,
   -p.c31,
   -p.c40,
   -p.c05,
   -p.c14,
   -p.c23,
   -p.c32,
   -p.c41,
   -p.c50,
   -p.c06,
   -p.c15,
   -p.c24,
   -p.c33,
   -p.c42,
   -p.c51,
   -p.c60,
   -p.c07,
   -p.c16,
   -p.c25,
   -p.c34,
   -p.c43,
   -p.c52,
   -p.c61,
   -p.c70,
   -p.c08,
   -p.c17,
   -p.c26,
   -p.c35,
   -p.c44,
   -p.c53,
   -p.c62,
   -p.c71,
   -p.c80,
   -p.c09,
   -p.c18,
   -p.c27,
   -p.c36,
   -p.c45,
   -p.c54,
   -p.c63,
   -p.c72,
   -p.c81,
   -p.c90⟩

def child (p : Coeff) (sx sy d : ℕ) : Coeff :=
  let q := opposite p
  ⟨(sub00 p sx sy d:ℤ)-(sub00 q sx sy d:ℤ),
   (sub01 p sx sy d:ℤ)-(sub01 q sx sy d:ℤ),
   (sub10 p sx sy d:ℤ)-(sub10 q sx sy d:ℤ),
   (sub02 p sx sy d:ℤ)-(sub02 q sx sy d:ℤ),
   (sub11 p sx sy d:ℤ)-(sub11 q sx sy d:ℤ),
   (sub20 p sx sy d:ℤ)-(sub20 q sx sy d:ℤ),
   (sub03 p sx sy d:ℤ)-(sub03 q sx sy d:ℤ),
   (sub12 p sx sy d:ℤ)-(sub12 q sx sy d:ℤ),
   (sub21 p sx sy d:ℤ)-(sub21 q sx sy d:ℤ),
   (sub30 p sx sy d:ℤ)-(sub30 q sx sy d:ℤ),
   (sub04 p sx sy d:ℤ)-(sub04 q sx sy d:ℤ),
   (sub13 p sx sy d:ℤ)-(sub13 q sx sy d:ℤ),
   (sub22 p sx sy d:ℤ)-(sub22 q sx sy d:ℤ),
   (sub31 p sx sy d:ℤ)-(sub31 q sx sy d:ℤ),
   (sub40 p sx sy d:ℤ)-(sub40 q sx sy d:ℤ),
   (sub05 p sx sy d:ℤ)-(sub05 q sx sy d:ℤ),
   (sub14 p sx sy d:ℤ)-(sub14 q sx sy d:ℤ),
   (sub23 p sx sy d:ℤ)-(sub23 q sx sy d:ℤ),
   (sub32 p sx sy d:ℤ)-(sub32 q sx sy d:ℤ),
   (sub41 p sx sy d:ℤ)-(sub41 q sx sy d:ℤ),
   (sub50 p sx sy d:ℤ)-(sub50 q sx sy d:ℤ),
   (sub06 p sx sy d:ℤ)-(sub06 q sx sy d:ℤ),
   (sub15 p sx sy d:ℤ)-(sub15 q sx sy d:ℤ),
   (sub24 p sx sy d:ℤ)-(sub24 q sx sy d:ℤ),
   (sub33 p sx sy d:ℤ)-(sub33 q sx sy d:ℤ),
   (sub42 p sx sy d:ℤ)-(sub42 q sx sy d:ℤ),
   (sub51 p sx sy d:ℤ)-(sub51 q sx sy d:ℤ),
   (sub60 p sx sy d:ℤ)-(sub60 q sx sy d:ℤ),
   (sub07 p sx sy d:ℤ)-(sub07 q sx sy d:ℤ),
   (sub16 p sx sy d:ℤ)-(sub16 q sx sy d:ℤ),
   (sub25 p sx sy d:ℤ)-(sub25 q sx sy d:ℤ),
   (sub34 p sx sy d:ℤ)-(sub34 q sx sy d:ℤ),
   (sub43 p sx sy d:ℤ)-(sub43 q sx sy d:ℤ),
   (sub52 p sx sy d:ℤ)-(sub52 q sx sy d:ℤ),
   (sub61 p sx sy d:ℤ)-(sub61 q sx sy d:ℤ),
   (sub70 p sx sy d:ℤ)-(sub70 q sx sy d:ℤ),
   (sub08 p sx sy d:ℤ)-(sub08 q sx sy d:ℤ),
   (sub17 p sx sy d:ℤ)-(sub17 q sx sy d:ℤ),
   (sub26 p sx sy d:ℤ)-(sub26 q sx sy d:ℤ),
   (sub35 p sx sy d:ℤ)-(sub35 q sx sy d:ℤ),
   (sub44 p sx sy d:ℤ)-(sub44 q sx sy d:ℤ),
   (sub53 p sx sy d:ℤ)-(sub53 q sx sy d:ℤ),
   (sub62 p sx sy d:ℤ)-(sub62 q sx sy d:ℤ),
   (sub71 p sx sy d:ℤ)-(sub71 q sx sy d:ℤ),
   (sub80 p sx sy d:ℤ)-(sub80 q sx sy d:ℤ),
   (sub09 p sx sy d:ℤ)-(sub09 q sx sy d:ℤ),
   (sub18 p sx sy d:ℤ)-(sub18 q sx sy d:ℤ),
   (sub27 p sx sy d:ℤ)-(sub27 q sx sy d:ℤ),
   (sub36 p sx sy d:ℤ)-(sub36 q sx sy d:ℤ),
   (sub45 p sx sy d:ℤ)-(sub45 q sx sy d:ℤ),
   (sub54 p sx sy d:ℤ)-(sub54 q sx sy d:ℤ),
   (sub63 p sx sy d:ℤ)-(sub63 q sx sy d:ℤ),
   (sub72 p sx sy d:ℤ)-(sub72 q sx sy d:ℤ),
   (sub81 p sx sy d:ℤ)-(sub81 q sx sy d:ℤ),
   (sub90 p sx sy d:ℤ)-(sub90 q sx sy d:ℤ)⟩

def direct (p : Coeff) (x y d : ℤ) : Coeff :=
  let a := decide (x<0)
  let b := decide (y<0)
  orient (child (orient p a b) x.natAbs y.natAbs d.toNat) a b

def test (p : Coeff) (K x y d : ℤ) : Bool :=
  fits (direct p x y d) (K*d^9) (512*x) (512*y) d

end Page.Affine.Rapid
