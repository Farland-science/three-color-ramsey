module

public import PageQuad

@[expose] public section

namespace Page.Fast
open Page.Box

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
   (if a then -p.c70 else p.c70)⟩

def sub00 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  (((((p.c00.toNat*_d^7 + p.c01.toNat*_sy*_d^6) + (p.c10.toNat*_sx*_d^6 + p.c02.toNat*_sy^2*_d^5)) + ((p.c11.toNat*_sx*_sy*_d^5 + p.c20.toNat*_sx^2*_d^5) + (p.c03.toNat*_sy^3*_d^4 + (p.c12.toNat*_sx*_sy^2*_d^4 + p.c21.toNat*_sx^2*_sy*_d^4)))) + (((p.c30.toNat*_sx^3*_d^4 + p.c04.toNat*_sy^4*_d^3) + (p.c13.toNat*_sx*_sy^3*_d^3 + p.c22.toNat*_sx^2*_sy^2*_d^3)) + ((p.c31.toNat*_sx^3*_sy*_d^3 + p.c40.toNat*_sx^4*_d^3) + (p.c05.toNat*_sy^5*_d^2 + (p.c14.toNat*_sx*_sy^4*_d^2 + p.c23.toNat*_sx^2*_sy^3*_d^2))))) + ((((p.c32.toNat*_sx^3*_sy^2*_d^2 + p.c41.toNat*_sx^4*_sy*_d^2) + (p.c50.toNat*_sx^5*_d^2 + p.c06.toNat*_sy^6*_d)) + ((p.c15.toNat*_sx*_sy^5*_d + p.c24.toNat*_sx^2*_sy^4*_d) + (p.c33.toNat*_sx^3*_sy^3*_d + (p.c42.toNat*_sx^4*_sy^2*_d + p.c51.toNat*_sx^5*_sy*_d)))) + (((p.c60.toNat*_sx^6*_d + p.c07.toNat*_sy^7) + (p.c16.toNat*_sx*_sy^6 + p.c25.toNat*_sx^2*_sy^5)) + ((p.c34.toNat*_sx^3*_sy^4 + p.c43.toNat*_sx^4*_sy^3) + (p.c52.toNat*_sx^5*_sy^2 + (p.c61.toNat*_sx^6*_sy + p.c70.toNat*_sx^7))))))

def sub01 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  ((((p.c01.toNat*_d^6 + (p.c02.toNat*2*_sy*_d^5 + p.c11.toNat*_sx*_d^5)) + ((p.c03.toNat*3*_sy^2*_d^4 + p.c12.toNat*2*_sx*_sy*_d^4) + (p.c21.toNat*_sx^2*_d^4 + p.c04.toNat*4*_sy^3*_d^3))) + ((p.c13.toNat*3*_sx*_sy^2*_d^3 + (p.c22.toNat*2*_sx^2*_sy*_d^3 + p.c31.toNat*_sx^3*_d^3)) + ((p.c05.toNat*5*_sy^4*_d^2 + p.c14.toNat*4*_sx*_sy^3*_d^2) + (p.c23.toNat*3*_sx^2*_sy^2*_d^2 + p.c32.toNat*2*_sx^3*_sy*_d^2)))) + (((p.c41.toNat*_sx^4*_d^2 + (p.c06.toNat*6*_sy^5*_d + p.c15.toNat*5*_sx*_sy^4*_d)) + ((p.c24.toNat*4*_sx^2*_sy^3*_d + p.c33.toNat*3*_sx^3*_sy^2*_d) + (p.c42.toNat*2*_sx^4*_sy*_d + p.c51.toNat*_sx^5*_d))) + ((p.c07.toNat*7*_sy^6 + (p.c16.toNat*6*_sx*_sy^5 + p.c25.toNat*5*_sx^2*_sy^4)) + ((p.c34.toNat*4*_sx^3*_sy^3 + p.c43.toNat*3*_sx^4*_sy^2) + (p.c52.toNat*2*_sx^5*_sy + p.c61.toNat*_sx^6)))))

def sub10 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  ((((p.c10.toNat*_d^6 + (p.c11.toNat*_sy*_d^5 + p.c20.toNat*2*_sx*_d^5)) + ((p.c12.toNat*_sy^2*_d^4 + p.c21.toNat*2*_sx*_sy*_d^4) + (p.c30.toNat*3*_sx^2*_d^4 + p.c13.toNat*_sy^3*_d^3))) + ((p.c22.toNat*2*_sx*_sy^2*_d^3 + (p.c31.toNat*3*_sx^2*_sy*_d^3 + p.c40.toNat*4*_sx^3*_d^3)) + ((p.c14.toNat*_sy^4*_d^2 + p.c23.toNat*2*_sx*_sy^3*_d^2) + (p.c32.toNat*3*_sx^2*_sy^2*_d^2 + p.c41.toNat*4*_sx^3*_sy*_d^2)))) + (((p.c50.toNat*5*_sx^4*_d^2 + (p.c15.toNat*_sy^5*_d + p.c24.toNat*2*_sx*_sy^4*_d)) + ((p.c33.toNat*3*_sx^2*_sy^3*_d + p.c42.toNat*4*_sx^3*_sy^2*_d) + (p.c51.toNat*5*_sx^4*_sy*_d + p.c60.toNat*6*_sx^5*_d))) + ((p.c16.toNat*_sy^6 + (p.c25.toNat*2*_sx*_sy^5 + p.c34.toNat*3*_sx^2*_sy^4)) + ((p.c43.toNat*4*_sx^3*_sy^3 + p.c52.toNat*5*_sx^4*_sy^2) + (p.c61.toNat*6*_sx^5*_sy + p.c70.toNat*7*_sx^6)))))

def sub02 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  ((((p.c02.toNat*_d^5 + p.c03.toNat*3*_sy*_d^4) + (p.c12.toNat*_sx*_d^4 + (p.c04.toNat*6*_sy^2*_d^3 + p.c13.toNat*3*_sx*_sy*_d^3))) + ((p.c22.toNat*_sx^2*_d^3 + p.c05.toNat*10*_sy^3*_d^2) + (p.c14.toNat*6*_sx*_sy^2*_d^2 + (p.c23.toNat*3*_sx^2*_sy*_d^2 + p.c32.toNat*_sx^3*_d^2)))) + (((p.c06.toNat*15*_sy^4*_d + p.c15.toNat*10*_sx*_sy^3*_d) + (p.c24.toNat*6*_sx^2*_sy^2*_d + (p.c33.toNat*3*_sx^3*_sy*_d + p.c42.toNat*_sx^4*_d))) + ((p.c07.toNat*21*_sy^5 + (p.c16.toNat*15*_sx*_sy^4 + p.c25.toNat*10*_sx^2*_sy^3)) + (p.c34.toNat*6*_sx^3*_sy^2 + (p.c43.toNat*3*_sx^4*_sy + p.c52.toNat*_sx^5)))))

def sub11 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  ((((p.c11.toNat*_d^5 + p.c12.toNat*2*_sy*_d^4) + (p.c21.toNat*2*_sx*_d^4 + (p.c13.toNat*3*_sy^2*_d^3 + p.c22.toNat*4*_sx*_sy*_d^3))) + ((p.c31.toNat*3*_sx^2*_d^3 + p.c14.toNat*4*_sy^3*_d^2) + (p.c23.toNat*6*_sx*_sy^2*_d^2 + (p.c32.toNat*6*_sx^2*_sy*_d^2 + p.c41.toNat*4*_sx^3*_d^2)))) + (((p.c15.toNat*5*_sy^4*_d + p.c24.toNat*8*_sx*_sy^3*_d) + (p.c33.toNat*9*_sx^2*_sy^2*_d + (p.c42.toNat*8*_sx^3*_sy*_d + p.c51.toNat*5*_sx^4*_d))) + ((p.c16.toNat*6*_sy^5 + (p.c25.toNat*10*_sx*_sy^4 + p.c34.toNat*12*_sx^2*_sy^3)) + (p.c43.toNat*12*_sx^3*_sy^2 + (p.c52.toNat*10*_sx^4*_sy + p.c61.toNat*6*_sx^5)))))

def sub20 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  ((((p.c20.toNat*_d^5 + p.c21.toNat*_sy*_d^4) + (p.c30.toNat*3*_sx*_d^4 + (p.c22.toNat*_sy^2*_d^3 + p.c31.toNat*3*_sx*_sy*_d^3))) + ((p.c40.toNat*6*_sx^2*_d^3 + p.c23.toNat*_sy^3*_d^2) + (p.c32.toNat*3*_sx*_sy^2*_d^2 + (p.c41.toNat*6*_sx^2*_sy*_d^2 + p.c50.toNat*10*_sx^3*_d^2)))) + (((p.c24.toNat*_sy^4*_d + p.c33.toNat*3*_sx*_sy^3*_d) + (p.c42.toNat*6*_sx^2*_sy^2*_d + (p.c51.toNat*10*_sx^3*_sy*_d + p.c60.toNat*15*_sx^4*_d))) + ((p.c25.toNat*_sy^5 + (p.c34.toNat*3*_sx*_sy^4 + p.c43.toNat*6*_sx^2*_sy^3)) + (p.c52.toNat*10*_sx^3*_sy^2 + (p.c61.toNat*15*_sx^4*_sy + p.c70.toNat*21*_sx^5)))))

def sub03 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  (((p.c03.toNat*_d^4 + (p.c04.toNat*4*_sy*_d^3 + p.c13.toNat*_sx*_d^3)) + ((p.c05.toNat*10*_sy^2*_d^2 + p.c14.toNat*4*_sx*_sy*_d^2) + (p.c23.toNat*_sx^2*_d^2 + p.c06.toNat*20*_sy^3*_d))) + (((p.c15.toNat*10*_sx*_sy^2*_d + p.c24.toNat*4*_sx^2*_sy*_d) + (p.c33.toNat*_sx^3*_d + p.c07.toNat*35*_sy^4)) + ((p.c16.toNat*20*_sx*_sy^3 + p.c25.toNat*10*_sx^2*_sy^2) + (p.c34.toNat*4*_sx^3*_sy + p.c43.toNat*_sx^4))))

def sub12 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  (((p.c12.toNat*_d^4 + (p.c13.toNat*3*_sy*_d^3 + p.c22.toNat*2*_sx*_d^3)) + ((p.c14.toNat*6*_sy^2*_d^2 + p.c23.toNat*6*_sx*_sy*_d^2) + (p.c32.toNat*3*_sx^2*_d^2 + p.c15.toNat*10*_sy^3*_d))) + (((p.c24.toNat*12*_sx*_sy^2*_d + p.c33.toNat*9*_sx^2*_sy*_d) + (p.c42.toNat*4*_sx^3*_d + p.c16.toNat*15*_sy^4)) + ((p.c25.toNat*20*_sx*_sy^3 + p.c34.toNat*18*_sx^2*_sy^2) + (p.c43.toNat*12*_sx^3*_sy + p.c52.toNat*5*_sx^4))))

def sub21 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  (((p.c21.toNat*_d^4 + (p.c22.toNat*2*_sy*_d^3 + p.c31.toNat*3*_sx*_d^3)) + ((p.c23.toNat*3*_sy^2*_d^2 + p.c32.toNat*6*_sx*_sy*_d^2) + (p.c41.toNat*6*_sx^2*_d^2 + p.c24.toNat*4*_sy^3*_d))) + (((p.c33.toNat*9*_sx*_sy^2*_d + p.c42.toNat*12*_sx^2*_sy*_d) + (p.c51.toNat*10*_sx^3*_d + p.c25.toNat*5*_sy^4)) + ((p.c34.toNat*12*_sx*_sy^3 + p.c43.toNat*18*_sx^2*_sy^2) + (p.c52.toNat*20*_sx^3*_sy + p.c61.toNat*15*_sx^4))))

def sub30 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  (((p.c30.toNat*_d^4 + (p.c31.toNat*_sy*_d^3 + p.c40.toNat*4*_sx*_d^3)) + ((p.c32.toNat*_sy^2*_d^2 + p.c41.toNat*4*_sx*_sy*_d^2) + (p.c50.toNat*10*_sx^2*_d^2 + p.c33.toNat*_sy^3*_d))) + (((p.c42.toNat*4*_sx*_sy^2*_d + p.c51.toNat*10*_sx^2*_sy*_d) + (p.c60.toNat*20*_sx^3*_d + p.c34.toNat*_sy^4)) + ((p.c43.toNat*4*_sx*_sy^3 + p.c52.toNat*10*_sx^2*_sy^2) + (p.c61.toNat*20*_sx^3*_sy + p.c70.toNat*35*_sx^4))))

def sub04 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  (((p.c04.toNat*_d^3 + p.c05.toNat*5*_sy*_d^2) + (p.c14.toNat*_sx*_d^2 + (p.c06.toNat*15*_sy^2*_d + p.c15.toNat*5*_sx*_sy*_d))) + ((p.c24.toNat*_sx^2*_d + p.c07.toNat*35*_sy^3) + (p.c16.toNat*15*_sx*_sy^2 + (p.c25.toNat*5*_sx^2*_sy + p.c34.toNat*_sx^3))))

def sub13 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  (((p.c13.toNat*_d^3 + p.c14.toNat*4*_sy*_d^2) + (p.c23.toNat*2*_sx*_d^2 + (p.c15.toNat*10*_sy^2*_d + p.c24.toNat*8*_sx*_sy*_d))) + ((p.c33.toNat*3*_sx^2*_d + p.c16.toNat*20*_sy^3) + (p.c25.toNat*20*_sx*_sy^2 + (p.c34.toNat*12*_sx^2*_sy + p.c43.toNat*4*_sx^3))))

def sub22 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  (((p.c22.toNat*_d^3 + p.c23.toNat*3*_sy*_d^2) + (p.c32.toNat*3*_sx*_d^2 + (p.c24.toNat*6*_sy^2*_d + p.c33.toNat*9*_sx*_sy*_d))) + ((p.c42.toNat*6*_sx^2*_d + p.c25.toNat*10*_sy^3) + (p.c34.toNat*18*_sx*_sy^2 + (p.c43.toNat*18*_sx^2*_sy + p.c52.toNat*10*_sx^3))))

def sub31 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  (((p.c31.toNat*_d^3 + p.c32.toNat*2*_sy*_d^2) + (p.c41.toNat*4*_sx*_d^2 + (p.c33.toNat*3*_sy^2*_d + p.c42.toNat*8*_sx*_sy*_d))) + ((p.c51.toNat*10*_sx^2*_d + p.c34.toNat*4*_sy^3) + (p.c43.toNat*12*_sx*_sy^2 + (p.c52.toNat*20*_sx^2*_sy + p.c61.toNat*20*_sx^3))))

def sub40 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  (((p.c40.toNat*_d^3 + p.c41.toNat*_sy*_d^2) + (p.c50.toNat*5*_sx*_d^2 + (p.c42.toNat*_sy^2*_d + p.c51.toNat*5*_sx*_sy*_d))) + ((p.c60.toNat*15*_sx^2*_d + p.c43.toNat*_sy^3) + (p.c52.toNat*5*_sx*_sy^2 + (p.c61.toNat*15*_sx^2*_sy + p.c70.toNat*35*_sx^3))))

def sub05 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  ((p.c05.toNat*_d^2 + (p.c06.toNat*6*_sy*_d + p.c15.toNat*_sx*_d)) + (p.c07.toNat*21*_sy^2 + (p.c16.toNat*6*_sx*_sy + p.c25.toNat*_sx^2)))

def sub14 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  ((p.c14.toNat*_d^2 + (p.c15.toNat*5*_sy*_d + p.c24.toNat*2*_sx*_d)) + (p.c16.toNat*15*_sy^2 + (p.c25.toNat*10*_sx*_sy + p.c34.toNat*3*_sx^2)))

def sub23 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  ((p.c23.toNat*_d^2 + (p.c24.toNat*4*_sy*_d + p.c33.toNat*3*_sx*_d)) + (p.c25.toNat*10*_sy^2 + (p.c34.toNat*12*_sx*_sy + p.c43.toNat*6*_sx^2)))

def sub32 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  ((p.c32.toNat*_d^2 + (p.c33.toNat*3*_sy*_d + p.c42.toNat*4*_sx*_d)) + (p.c34.toNat*6*_sy^2 + (p.c43.toNat*12*_sx*_sy + p.c52.toNat*10*_sx^2)))

def sub41 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  ((p.c41.toNat*_d^2 + (p.c42.toNat*2*_sy*_d + p.c51.toNat*5*_sx*_d)) + (p.c43.toNat*3*_sy^2 + (p.c52.toNat*10*_sx*_sy + p.c61.toNat*15*_sx^2)))

def sub50 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  ((p.c50.toNat*_d^2 + (p.c51.toNat*_sy*_d + p.c60.toNat*6*_sx*_d)) + (p.c52.toNat*_sy^2 + (p.c61.toNat*6*_sx*_sy + p.c70.toNat*21*_sx^2)))

def sub06 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  (p.c06.toNat*_d + (p.c07.toNat*7*_sy + p.c16.toNat*_sx))

def sub15 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  (p.c15.toNat*_d + (p.c16.toNat*6*_sy + p.c25.toNat*2*_sx))

def sub24 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  (p.c24.toNat*_d + (p.c25.toNat*5*_sy + p.c34.toNat*3*_sx))

def sub33 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  (p.c33.toNat*_d + (p.c34.toNat*4*_sy + p.c43.toNat*4*_sx))

def sub42 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  (p.c42.toNat*_d + (p.c43.toNat*3*_sy + p.c52.toNat*5*_sx))

def sub51 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  (p.c51.toNat*_d + (p.c52.toNat*2*_sy + p.c61.toNat*6*_sx))

def sub60 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  (p.c60.toNat*_d + (p.c61.toNat*_sy + p.c70.toNat*7*_sx))

def sub07 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  p.c07.toNat

def sub16 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  p.c16.toNat

def sub25 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  p.c25.toNat

def sub34 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  p.c34.toNat

def sub43 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  p.c43.toNat

def sub52 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  p.c52.toNat

def sub61 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  p.c61.toNat

def sub70 (p : Coeff) (_sx _sy _d : ℕ) : ℕ :=
  p.c70.toNat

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
   -p.c70⟩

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
   (sub70 p sx sy d:ℤ)-(sub70 q sx sy d:ℤ)⟩

def direct (p : Coeff) (x y d : ℤ) : Coeff :=
  let a := decide (x<0)
  let b := decide (y<0)
  orient (child (orient p a b) x.natAbs y.natAbs d.toNat) a b

def test (p : Coeff) (K x y d : ℤ) : Bool :=
  fits (direct p x y d) (K*d^7) (512*x) (512*y) d

end Page.Fast
