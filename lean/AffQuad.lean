module

public import AffData
public import PageExp

@[expose] public section

/-! Fixed-degree Taylor translations for dyadic squares. All arithmetic
in the Boolean verifier is integer arithmetic. -/
namespace Page.Affine.Box

def sub00 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  (((((p.c00*_d^9 + (p.c01*_sy*_d^8 + p.c10*_sx*_d^8)) + (p.c02*_sy^2*_d^7 + (p.c11*_sx*_sy*_d^7 + p.c20*_sx^2*_d^7))) + ((p.c03*_sy^3*_d^6 + (p.c12*_sx*_sy^2*_d^6 + p.c21*_sx^2*_sy*_d^6)) + ((p.c30*_sx^3*_d^6 + p.c04*_sy^4*_d^5) + (p.c13*_sx*_sy^3*_d^5 + p.c22*_sx^2*_sy^2*_d^5)))) + (((p.c31*_sx^3*_sy*_d^5 + (p.c40*_sx^4*_d^5 + p.c05*_sy^5*_d^4)) + ((p.c14*_sx*_sy^4*_d^4 + p.c23*_sx^2*_sy^3*_d^4) + (p.c32*_sx^3*_sy^2*_d^4 + p.c41*_sx^4*_sy*_d^4))) + ((p.c50*_sx^5*_d^4 + (p.c06*_sy^6*_d^3 + p.c15*_sx*_sy^5*_d^3)) + ((p.c24*_sx^2*_sy^4*_d^3 + p.c33*_sx^3*_sy^3*_d^3) + (p.c42*_sx^4*_sy^2*_d^3 + p.c51*_sx^5*_sy*_d^3))))) + ((((p.c60*_sx^6*_d^3 + (p.c07*_sy^7*_d^2 + p.c16*_sx*_sy^6*_d^2)) + ((p.c25*_sx^2*_sy^5*_d^2 + p.c34*_sx^3*_sy^4*_d^2) + (p.c43*_sx^4*_sy^3*_d^2 + p.c52*_sx^5*_sy^2*_d^2))) + ((p.c61*_sx^6*_sy*_d^2 + (p.c70*_sx^7*_d^2 + p.c08*_sy^8*_d)) + ((p.c17*_sx*_sy^7*_d + p.c26*_sx^2*_sy^6*_d) + (p.c35*_sx^3*_sy^5*_d + p.c44*_sx^4*_sy^4*_d)))) + (((p.c53*_sx^5*_sy^3*_d + (p.c62*_sx^6*_sy^2*_d + p.c71*_sx^7*_sy*_d)) + ((p.c80*_sx^8*_d + p.c09*_sy^9) + (p.c18*_sx*_sy^8 + p.c27*_sx^2*_sy^7))) + ((p.c36*_sx^3*_sy^6 + (p.c45*_sx^4*_sy^5 + p.c54*_sx^5*_sy^4)) + ((p.c63*_sx^6*_sy^3 + p.c72*_sx^7*_sy^2) + (p.c81*_sx^8*_sy + p.c90*_sx^9))))))

def sub01 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  (((((p.c01*_d^8 + p.c02*2*_sy*_d^7) + (p.c11*_sx*_d^7 + (p.c03*3*_sy^2*_d^6 + p.c12*2*_sx*_sy*_d^6))) + ((p.c21*_sx^2*_d^6 + (p.c04*4*_sy^3*_d^5 + p.c13*3*_sx*_sy^2*_d^5)) + (p.c22*2*_sx^2*_sy*_d^5 + (p.c31*_sx^3*_d^5 + p.c05*5*_sy^4*_d^4)))) + (((p.c14*4*_sx*_sy^3*_d^4 + p.c23*3*_sx^2*_sy^2*_d^4) + (p.c32*2*_sx^3*_sy*_d^4 + (p.c41*_sx^4*_d^4 + p.c06*6*_sy^5*_d^3))) + ((p.c15*5*_sx*_sy^4*_d^3 + (p.c24*4*_sx^2*_sy^3*_d^3 + p.c33*3*_sx^3*_sy^2*_d^3)) + (p.c42*2*_sx^4*_sy*_d^3 + (p.c51*_sx^5*_d^3 + p.c07*7*_sy^6*_d^2))))) + ((((p.c16*6*_sx*_sy^5*_d^2 + p.c25*5*_sx^2*_sy^4*_d^2) + (p.c34*4*_sx^3*_sy^3*_d^2 + (p.c43*3*_sx^4*_sy^2*_d^2 + p.c52*2*_sx^5*_sy*_d^2))) + ((p.c61*_sx^6*_d^2 + (p.c08*8*_sy^7*_d + p.c17*7*_sx*_sy^6*_d)) + (p.c26*6*_sx^2*_sy^5*_d + (p.c35*5*_sx^3*_sy^4*_d + p.c44*4*_sx^4*_sy^3*_d)))) + (((p.c53*3*_sx^5*_sy^2*_d + (p.c62*2*_sx^6*_sy*_d + p.c71*_sx^7*_d)) + (p.c09*9*_sy^8 + (p.c18*8*_sx*_sy^7 + p.c27*7*_sx^2*_sy^6))) + ((p.c36*6*_sx^3*_sy^5 + (p.c45*5*_sx^4*_sy^4 + p.c54*4*_sx^5*_sy^3)) + (p.c63*3*_sx^6*_sy^2 + (p.c72*2*_sx^7*_sy + p.c81*_sx^8))))))

def sub10 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  (((((p.c10*_d^8 + p.c11*_sy*_d^7) + (p.c20*2*_sx*_d^7 + (p.c12*_sy^2*_d^6 + p.c21*2*_sx*_sy*_d^6))) + ((p.c30*3*_sx^2*_d^6 + (p.c13*_sy^3*_d^5 + p.c22*2*_sx*_sy^2*_d^5)) + (p.c31*3*_sx^2*_sy*_d^5 + (p.c40*4*_sx^3*_d^5 + p.c14*_sy^4*_d^4)))) + (((p.c23*2*_sx*_sy^3*_d^4 + p.c32*3*_sx^2*_sy^2*_d^4) + (p.c41*4*_sx^3*_sy*_d^4 + (p.c50*5*_sx^4*_d^4 + p.c15*_sy^5*_d^3))) + ((p.c24*2*_sx*_sy^4*_d^3 + (p.c33*3*_sx^2*_sy^3*_d^3 + p.c42*4*_sx^3*_sy^2*_d^3)) + (p.c51*5*_sx^4*_sy*_d^3 + (p.c60*6*_sx^5*_d^3 + p.c16*_sy^6*_d^2))))) + ((((p.c25*2*_sx*_sy^5*_d^2 + p.c34*3*_sx^2*_sy^4*_d^2) + (p.c43*4*_sx^3*_sy^3*_d^2 + (p.c52*5*_sx^4*_sy^2*_d^2 + p.c61*6*_sx^5*_sy*_d^2))) + ((p.c70*7*_sx^6*_d^2 + (p.c17*_sy^7*_d + p.c26*2*_sx*_sy^6*_d)) + (p.c35*3*_sx^2*_sy^5*_d + (p.c44*4*_sx^3*_sy^4*_d + p.c53*5*_sx^4*_sy^3*_d)))) + (((p.c62*6*_sx^5*_sy^2*_d + (p.c71*7*_sx^6*_sy*_d + p.c80*8*_sx^7*_d)) + (p.c18*_sy^8 + (p.c27*2*_sx*_sy^7 + p.c36*3*_sx^2*_sy^6))) + ((p.c45*4*_sx^3*_sy^5 + (p.c54*5*_sx^4*_sy^4 + p.c63*6*_sx^5*_sy^3)) + (p.c72*7*_sx^6*_sy^2 + (p.c81*8*_sx^7*_sy + p.c90*9*_sx^8))))))

def sub02 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  (((((p.c02*_d^7 + p.c03*3*_sy*_d^6) + (p.c12*_sx*_d^6 + p.c04*6*_sy^2*_d^5)) + ((p.c13*3*_sx*_sy*_d^5 + p.c22*_sx^2*_d^5) + (p.c05*10*_sy^3*_d^4 + (p.c14*6*_sx*_sy^2*_d^4 + p.c23*3*_sx^2*_sy*_d^4)))) + (((p.c32*_sx^3*_d^4 + p.c06*15*_sy^4*_d^3) + (p.c15*10*_sx*_sy^3*_d^3 + p.c24*6*_sx^2*_sy^2*_d^3)) + ((p.c33*3*_sx^3*_sy*_d^3 + p.c42*_sx^4*_d^3) + (p.c07*21*_sy^5*_d^2 + (p.c16*15*_sx*_sy^4*_d^2 + p.c25*10*_sx^2*_sy^3*_d^2))))) + ((((p.c34*6*_sx^3*_sy^2*_d^2 + p.c43*3*_sx^4*_sy*_d^2) + (p.c52*_sx^5*_d^2 + p.c08*28*_sy^6*_d)) + ((p.c17*21*_sx*_sy^5*_d + p.c26*15*_sx^2*_sy^4*_d) + (p.c35*10*_sx^3*_sy^3*_d + (p.c44*6*_sx^4*_sy^2*_d + p.c53*3*_sx^5*_sy*_d)))) + (((p.c62*_sx^6*_d + p.c09*36*_sy^7) + (p.c18*28*_sx*_sy^6 + p.c27*21*_sx^2*_sy^5)) + ((p.c36*15*_sx^3*_sy^4 + p.c45*10*_sx^4*_sy^3) + (p.c54*6*_sx^5*_sy^2 + (p.c63*3*_sx^6*_sy + p.c72*_sx^7))))))

def sub11 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  (((((p.c11*_d^7 + p.c12*2*_sy*_d^6) + (p.c21*2*_sx*_d^6 + p.c13*3*_sy^2*_d^5)) + ((p.c22*4*_sx*_sy*_d^5 + p.c31*3*_sx^2*_d^5) + (p.c14*4*_sy^3*_d^4 + (p.c23*6*_sx*_sy^2*_d^4 + p.c32*6*_sx^2*_sy*_d^4)))) + (((p.c41*4*_sx^3*_d^4 + p.c15*5*_sy^4*_d^3) + (p.c24*8*_sx*_sy^3*_d^3 + p.c33*9*_sx^2*_sy^2*_d^3)) + ((p.c42*8*_sx^3*_sy*_d^3 + p.c51*5*_sx^4*_d^3) + (p.c16*6*_sy^5*_d^2 + (p.c25*10*_sx*_sy^4*_d^2 + p.c34*12*_sx^2*_sy^3*_d^2))))) + ((((p.c43*12*_sx^3*_sy^2*_d^2 + p.c52*10*_sx^4*_sy*_d^2) + (p.c61*6*_sx^5*_d^2 + p.c17*7*_sy^6*_d)) + ((p.c26*12*_sx*_sy^5*_d + p.c35*15*_sx^2*_sy^4*_d) + (p.c44*16*_sx^3*_sy^3*_d + (p.c53*15*_sx^4*_sy^2*_d + p.c62*12*_sx^5*_sy*_d)))) + (((p.c71*7*_sx^6*_d + p.c18*8*_sy^7) + (p.c27*14*_sx*_sy^6 + p.c36*18*_sx^2*_sy^5)) + ((p.c45*20*_sx^3*_sy^4 + p.c54*20*_sx^4*_sy^3) + (p.c63*18*_sx^5*_sy^2 + (p.c72*14*_sx^6*_sy + p.c81*8*_sx^7))))))

def sub20 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  (((((p.c20*_d^7 + p.c21*_sy*_d^6) + (p.c30*3*_sx*_d^6 + p.c22*_sy^2*_d^5)) + ((p.c31*3*_sx*_sy*_d^5 + p.c40*6*_sx^2*_d^5) + (p.c23*_sy^3*_d^4 + (p.c32*3*_sx*_sy^2*_d^4 + p.c41*6*_sx^2*_sy*_d^4)))) + (((p.c50*10*_sx^3*_d^4 + p.c24*_sy^4*_d^3) + (p.c33*3*_sx*_sy^3*_d^3 + p.c42*6*_sx^2*_sy^2*_d^3)) + ((p.c51*10*_sx^3*_sy*_d^3 + p.c60*15*_sx^4*_d^3) + (p.c25*_sy^5*_d^2 + (p.c34*3*_sx*_sy^4*_d^2 + p.c43*6*_sx^2*_sy^3*_d^2))))) + ((((p.c52*10*_sx^3*_sy^2*_d^2 + p.c61*15*_sx^4*_sy*_d^2) + (p.c70*21*_sx^5*_d^2 + p.c26*_sy^6*_d)) + ((p.c35*3*_sx*_sy^5*_d + p.c44*6*_sx^2*_sy^4*_d) + (p.c53*10*_sx^3*_sy^3*_d + (p.c62*15*_sx^4*_sy^2*_d + p.c71*21*_sx^5*_sy*_d)))) + (((p.c80*28*_sx^6*_d + p.c27*_sy^7) + (p.c36*3*_sx*_sy^6 + p.c45*6*_sx^2*_sy^5)) + ((p.c54*10*_sx^3*_sy^4 + p.c63*15*_sx^4*_sy^3) + (p.c72*21*_sx^5*_sy^2 + (p.c81*28*_sx^6*_sy + p.c90*36*_sx^7))))))

def sub03 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  ((((p.c03*_d^6 + (p.c04*4*_sy*_d^5 + p.c13*_sx*_d^5)) + ((p.c05*10*_sy^2*_d^4 + p.c14*4*_sx*_sy*_d^4) + (p.c23*_sx^2*_d^4 + p.c06*20*_sy^3*_d^3))) + ((p.c15*10*_sx*_sy^2*_d^3 + (p.c24*4*_sx^2*_sy*_d^3 + p.c33*_sx^3*_d^3)) + ((p.c07*35*_sy^4*_d^2 + p.c16*20*_sx*_sy^3*_d^2) + (p.c25*10*_sx^2*_sy^2*_d^2 + p.c34*4*_sx^3*_sy*_d^2)))) + (((p.c43*_sx^4*_d^2 + (p.c08*56*_sy^5*_d + p.c17*35*_sx*_sy^4*_d)) + ((p.c26*20*_sx^2*_sy^3*_d + p.c35*10*_sx^3*_sy^2*_d) + (p.c44*4*_sx^4*_sy*_d + p.c53*_sx^5*_d))) + ((p.c09*84*_sy^6 + (p.c18*56*_sx*_sy^5 + p.c27*35*_sx^2*_sy^4)) + ((p.c36*20*_sx^3*_sy^3 + p.c45*10*_sx^4*_sy^2) + (p.c54*4*_sx^5*_sy + p.c63*_sx^6)))))

def sub12 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  ((((p.c12*_d^6 + (p.c13*3*_sy*_d^5 + p.c22*2*_sx*_d^5)) + ((p.c14*6*_sy^2*_d^4 + p.c23*6*_sx*_sy*_d^4) + (p.c32*3*_sx^2*_d^4 + p.c15*10*_sy^3*_d^3))) + ((p.c24*12*_sx*_sy^2*_d^3 + (p.c33*9*_sx^2*_sy*_d^3 + p.c42*4*_sx^3*_d^3)) + ((p.c16*15*_sy^4*_d^2 + p.c25*20*_sx*_sy^3*_d^2) + (p.c34*18*_sx^2*_sy^2*_d^2 + p.c43*12*_sx^3*_sy*_d^2)))) + (((p.c52*5*_sx^4*_d^2 + (p.c17*21*_sy^5*_d + p.c26*30*_sx*_sy^4*_d)) + ((p.c35*30*_sx^2*_sy^3*_d + p.c44*24*_sx^3*_sy^2*_d) + (p.c53*15*_sx^4*_sy*_d + p.c62*6*_sx^5*_d))) + ((p.c18*28*_sy^6 + (p.c27*42*_sx*_sy^5 + p.c36*45*_sx^2*_sy^4)) + ((p.c45*40*_sx^3*_sy^3 + p.c54*30*_sx^4*_sy^2) + (p.c63*18*_sx^5*_sy + p.c72*7*_sx^6)))))

def sub21 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  ((((p.c21*_d^6 + (p.c22*2*_sy*_d^5 + p.c31*3*_sx*_d^5)) + ((p.c23*3*_sy^2*_d^4 + p.c32*6*_sx*_sy*_d^4) + (p.c41*6*_sx^2*_d^4 + p.c24*4*_sy^3*_d^3))) + ((p.c33*9*_sx*_sy^2*_d^3 + (p.c42*12*_sx^2*_sy*_d^3 + p.c51*10*_sx^3*_d^3)) + ((p.c25*5*_sy^4*_d^2 + p.c34*12*_sx*_sy^3*_d^2) + (p.c43*18*_sx^2*_sy^2*_d^2 + p.c52*20*_sx^3*_sy*_d^2)))) + (((p.c61*15*_sx^4*_d^2 + (p.c26*6*_sy^5*_d + p.c35*15*_sx*_sy^4*_d)) + ((p.c44*24*_sx^2*_sy^3*_d + p.c53*30*_sx^3*_sy^2*_d) + (p.c62*30*_sx^4*_sy*_d + p.c71*21*_sx^5*_d))) + ((p.c27*7*_sy^6 + (p.c36*18*_sx*_sy^5 + p.c45*30*_sx^2*_sy^4)) + ((p.c54*40*_sx^3*_sy^3 + p.c63*45*_sx^4*_sy^2) + (p.c72*42*_sx^5*_sy + p.c81*28*_sx^6)))))

def sub30 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  ((((p.c30*_d^6 + (p.c31*_sy*_d^5 + p.c40*4*_sx*_d^5)) + ((p.c32*_sy^2*_d^4 + p.c41*4*_sx*_sy*_d^4) + (p.c50*10*_sx^2*_d^4 + p.c33*_sy^3*_d^3))) + ((p.c42*4*_sx*_sy^2*_d^3 + (p.c51*10*_sx^2*_sy*_d^3 + p.c60*20*_sx^3*_d^3)) + ((p.c34*_sy^4*_d^2 + p.c43*4*_sx*_sy^3*_d^2) + (p.c52*10*_sx^2*_sy^2*_d^2 + p.c61*20*_sx^3*_sy*_d^2)))) + (((p.c70*35*_sx^4*_d^2 + (p.c35*_sy^5*_d + p.c44*4*_sx*_sy^4*_d)) + ((p.c53*10*_sx^2*_sy^3*_d + p.c62*20*_sx^3*_sy^2*_d) + (p.c71*35*_sx^4*_sy*_d + p.c80*56*_sx^5*_d))) + ((p.c36*_sy^6 + (p.c45*4*_sx*_sy^5 + p.c54*10*_sx^2*_sy^4)) + ((p.c63*20*_sx^3*_sy^3 + p.c72*35*_sx^4*_sy^2) + (p.c81*56*_sx^5*_sy + p.c90*84*_sx^6)))))

def sub04 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  ((((p.c04*_d^5 + p.c05*5*_sy*_d^4) + (p.c14*_sx*_d^4 + (p.c06*15*_sy^2*_d^3 + p.c15*5*_sx*_sy*_d^3))) + ((p.c24*_sx^2*_d^3 + p.c07*35*_sy^3*_d^2) + (p.c16*15*_sx*_sy^2*_d^2 + (p.c25*5*_sx^2*_sy*_d^2 + p.c34*_sx^3*_d^2)))) + (((p.c08*70*_sy^4*_d + p.c17*35*_sx*_sy^3*_d) + (p.c26*15*_sx^2*_sy^2*_d + (p.c35*5*_sx^3*_sy*_d + p.c44*_sx^4*_d))) + ((p.c09*126*_sy^5 + (p.c18*70*_sx*_sy^4 + p.c27*35*_sx^2*_sy^3)) + (p.c36*15*_sx^3*_sy^2 + (p.c45*5*_sx^4*_sy + p.c54*_sx^5)))))

def sub13 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  ((((p.c13*_d^5 + p.c14*4*_sy*_d^4) + (p.c23*2*_sx*_d^4 + (p.c15*10*_sy^2*_d^3 + p.c24*8*_sx*_sy*_d^3))) + ((p.c33*3*_sx^2*_d^3 + p.c16*20*_sy^3*_d^2) + (p.c25*20*_sx*_sy^2*_d^2 + (p.c34*12*_sx^2*_sy*_d^2 + p.c43*4*_sx^3*_d^2)))) + (((p.c17*35*_sy^4*_d + p.c26*40*_sx*_sy^3*_d) + (p.c35*30*_sx^2*_sy^2*_d + (p.c44*16*_sx^3*_sy*_d + p.c53*5*_sx^4*_d))) + ((p.c18*56*_sy^5 + (p.c27*70*_sx*_sy^4 + p.c36*60*_sx^2*_sy^3)) + (p.c45*40*_sx^3*_sy^2 + (p.c54*20*_sx^4*_sy + p.c63*6*_sx^5)))))

def sub22 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  ((((p.c22*_d^5 + p.c23*3*_sy*_d^4) + (p.c32*3*_sx*_d^4 + (p.c24*6*_sy^2*_d^3 + p.c33*9*_sx*_sy*_d^3))) + ((p.c42*6*_sx^2*_d^3 + p.c25*10*_sy^3*_d^2) + (p.c34*18*_sx*_sy^2*_d^2 + (p.c43*18*_sx^2*_sy*_d^2 + p.c52*10*_sx^3*_d^2)))) + (((p.c26*15*_sy^4*_d + p.c35*30*_sx*_sy^3*_d) + (p.c44*36*_sx^2*_sy^2*_d + (p.c53*30*_sx^3*_sy*_d + p.c62*15*_sx^4*_d))) + ((p.c27*21*_sy^5 + (p.c36*45*_sx*_sy^4 + p.c45*60*_sx^2*_sy^3)) + (p.c54*60*_sx^3*_sy^2 + (p.c63*45*_sx^4*_sy + p.c72*21*_sx^5)))))

def sub31 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  ((((p.c31*_d^5 + p.c32*2*_sy*_d^4) + (p.c41*4*_sx*_d^4 + (p.c33*3*_sy^2*_d^3 + p.c42*8*_sx*_sy*_d^3))) + ((p.c51*10*_sx^2*_d^3 + p.c34*4*_sy^3*_d^2) + (p.c43*12*_sx*_sy^2*_d^2 + (p.c52*20*_sx^2*_sy*_d^2 + p.c61*20*_sx^3*_d^2)))) + (((p.c35*5*_sy^4*_d + p.c44*16*_sx*_sy^3*_d) + (p.c53*30*_sx^2*_sy^2*_d + (p.c62*40*_sx^3*_sy*_d + p.c71*35*_sx^4*_d))) + ((p.c36*6*_sy^5 + (p.c45*20*_sx*_sy^4 + p.c54*40*_sx^2*_sy^3)) + (p.c63*60*_sx^3*_sy^2 + (p.c72*70*_sx^4*_sy + p.c81*56*_sx^5)))))

def sub40 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  ((((p.c40*_d^5 + p.c41*_sy*_d^4) + (p.c50*5*_sx*_d^4 + (p.c42*_sy^2*_d^3 + p.c51*5*_sx*_sy*_d^3))) + ((p.c60*15*_sx^2*_d^3 + p.c43*_sy^3*_d^2) + (p.c52*5*_sx*_sy^2*_d^2 + (p.c61*15*_sx^2*_sy*_d^2 + p.c70*35*_sx^3*_d^2)))) + (((p.c44*_sy^4*_d + p.c53*5*_sx*_sy^3*_d) + (p.c62*15*_sx^2*_sy^2*_d + (p.c71*35*_sx^3*_sy*_d + p.c80*70*_sx^4*_d))) + ((p.c45*_sy^5 + (p.c54*5*_sx*_sy^4 + p.c63*15*_sx^2*_sy^3)) + (p.c72*35*_sx^3*_sy^2 + (p.c81*70*_sx^4*_sy + p.c90*126*_sx^5)))))

def sub05 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  (((p.c05*_d^4 + (p.c06*6*_sy*_d^3 + p.c15*_sx*_d^3)) + ((p.c07*21*_sy^2*_d^2 + p.c16*6*_sx*_sy*_d^2) + (p.c25*_sx^2*_d^2 + p.c08*56*_sy^3*_d))) + (((p.c17*21*_sx*_sy^2*_d + p.c26*6*_sx^2*_sy*_d) + (p.c35*_sx^3*_d + p.c09*126*_sy^4)) + ((p.c18*56*_sx*_sy^3 + p.c27*21*_sx^2*_sy^2) + (p.c36*6*_sx^3*_sy + p.c45*_sx^4))))

def sub14 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  (((p.c14*_d^4 + (p.c15*5*_sy*_d^3 + p.c24*2*_sx*_d^3)) + ((p.c16*15*_sy^2*_d^2 + p.c25*10*_sx*_sy*_d^2) + (p.c34*3*_sx^2*_d^2 + p.c17*35*_sy^3*_d))) + (((p.c26*30*_sx*_sy^2*_d + p.c35*15*_sx^2*_sy*_d) + (p.c44*4*_sx^3*_d + p.c18*70*_sy^4)) + ((p.c27*70*_sx*_sy^3 + p.c36*45*_sx^2*_sy^2) + (p.c45*20*_sx^3*_sy + p.c54*5*_sx^4))))

def sub23 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  (((p.c23*_d^4 + (p.c24*4*_sy*_d^3 + p.c33*3*_sx*_d^3)) + ((p.c25*10*_sy^2*_d^2 + p.c34*12*_sx*_sy*_d^2) + (p.c43*6*_sx^2*_d^2 + p.c26*20*_sy^3*_d))) + (((p.c35*30*_sx*_sy^2*_d + p.c44*24*_sx^2*_sy*_d) + (p.c53*10*_sx^3*_d + p.c27*35*_sy^4)) + ((p.c36*60*_sx*_sy^3 + p.c45*60*_sx^2*_sy^2) + (p.c54*40*_sx^3*_sy + p.c63*15*_sx^4))))

def sub32 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  (((p.c32*_d^4 + (p.c33*3*_sy*_d^3 + p.c42*4*_sx*_d^3)) + ((p.c34*6*_sy^2*_d^2 + p.c43*12*_sx*_sy*_d^2) + (p.c52*10*_sx^2*_d^2 + p.c35*10*_sy^3*_d))) + (((p.c44*24*_sx*_sy^2*_d + p.c53*30*_sx^2*_sy*_d) + (p.c62*20*_sx^3*_d + p.c36*15*_sy^4)) + ((p.c45*40*_sx*_sy^3 + p.c54*60*_sx^2*_sy^2) + (p.c63*60*_sx^3*_sy + p.c72*35*_sx^4))))

def sub41 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  (((p.c41*_d^4 + (p.c42*2*_sy*_d^3 + p.c51*5*_sx*_d^3)) + ((p.c43*3*_sy^2*_d^2 + p.c52*10*_sx*_sy*_d^2) + (p.c61*15*_sx^2*_d^2 + p.c44*4*_sy^3*_d))) + (((p.c53*15*_sx*_sy^2*_d + p.c62*30*_sx^2*_sy*_d) + (p.c71*35*_sx^3*_d + p.c45*5*_sy^4)) + ((p.c54*20*_sx*_sy^3 + p.c63*45*_sx^2*_sy^2) + (p.c72*70*_sx^3*_sy + p.c81*70*_sx^4))))

def sub50 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  (((p.c50*_d^4 + (p.c51*_sy*_d^3 + p.c60*6*_sx*_d^3)) + ((p.c52*_sy^2*_d^2 + p.c61*6*_sx*_sy*_d^2) + (p.c70*21*_sx^2*_d^2 + p.c53*_sy^3*_d))) + (((p.c62*6*_sx*_sy^2*_d + p.c71*21*_sx^2*_sy*_d) + (p.c80*56*_sx^3*_d + p.c54*_sy^4)) + ((p.c63*6*_sx*_sy^3 + p.c72*21*_sx^2*_sy^2) + (p.c81*56*_sx^3*_sy + p.c90*126*_sx^4))))

def sub06 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  (((p.c06*_d^3 + p.c07*7*_sy*_d^2) + (p.c16*_sx*_d^2 + (p.c08*28*_sy^2*_d + p.c17*7*_sx*_sy*_d))) + ((p.c26*_sx^2*_d + p.c09*84*_sy^3) + (p.c18*28*_sx*_sy^2 + (p.c27*7*_sx^2*_sy + p.c36*_sx^3))))

def sub15 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  (((p.c15*_d^3 + p.c16*6*_sy*_d^2) + (p.c25*2*_sx*_d^2 + (p.c17*21*_sy^2*_d + p.c26*12*_sx*_sy*_d))) + ((p.c35*3*_sx^2*_d + p.c18*56*_sy^3) + (p.c27*42*_sx*_sy^2 + (p.c36*18*_sx^2*_sy + p.c45*4*_sx^3))))

def sub24 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  (((p.c24*_d^3 + p.c25*5*_sy*_d^2) + (p.c34*3*_sx*_d^2 + (p.c26*15*_sy^2*_d + p.c35*15*_sx*_sy*_d))) + ((p.c44*6*_sx^2*_d + p.c27*35*_sy^3) + (p.c36*45*_sx*_sy^2 + (p.c45*30*_sx^2*_sy + p.c54*10*_sx^3))))

def sub33 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  (((p.c33*_d^3 + p.c34*4*_sy*_d^2) + (p.c43*4*_sx*_d^2 + (p.c35*10*_sy^2*_d + p.c44*16*_sx*_sy*_d))) + ((p.c53*10*_sx^2*_d + p.c36*20*_sy^3) + (p.c45*40*_sx*_sy^2 + (p.c54*40*_sx^2*_sy + p.c63*20*_sx^3))))

def sub42 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  (((p.c42*_d^3 + p.c43*3*_sy*_d^2) + (p.c52*5*_sx*_d^2 + (p.c44*6*_sy^2*_d + p.c53*15*_sx*_sy*_d))) + ((p.c62*15*_sx^2*_d + p.c45*10*_sy^3) + (p.c54*30*_sx*_sy^2 + (p.c63*45*_sx^2*_sy + p.c72*35*_sx^3))))

def sub51 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  (((p.c51*_d^3 + p.c52*2*_sy*_d^2) + (p.c61*6*_sx*_d^2 + (p.c53*3*_sy^2*_d + p.c62*12*_sx*_sy*_d))) + ((p.c71*21*_sx^2*_d + p.c54*4*_sy^3) + (p.c63*18*_sx*_sy^2 + (p.c72*42*_sx^2*_sy + p.c81*56*_sx^3))))

def sub60 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  (((p.c60*_d^3 + p.c61*_sy*_d^2) + (p.c70*7*_sx*_d^2 + (p.c62*_sy^2*_d + p.c71*7*_sx*_sy*_d))) + ((p.c80*28*_sx^2*_d + p.c63*_sy^3) + (p.c72*7*_sx*_sy^2 + (p.c81*28*_sx^2*_sy + p.c90*84*_sx^3))))

def sub07 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  ((p.c07*_d^2 + (p.c08*8*_sy*_d + p.c17*_sx*_d)) + (p.c09*36*_sy^2 + (p.c18*8*_sx*_sy + p.c27*_sx^2)))

def sub16 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  ((p.c16*_d^2 + (p.c17*7*_sy*_d + p.c26*2*_sx*_d)) + (p.c18*28*_sy^2 + (p.c27*14*_sx*_sy + p.c36*3*_sx^2)))

def sub25 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  ((p.c25*_d^2 + (p.c26*6*_sy*_d + p.c35*3*_sx*_d)) + (p.c27*21*_sy^2 + (p.c36*18*_sx*_sy + p.c45*6*_sx^2)))

def sub34 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  ((p.c34*_d^2 + (p.c35*5*_sy*_d + p.c44*4*_sx*_d)) + (p.c36*15*_sy^2 + (p.c45*20*_sx*_sy + p.c54*10*_sx^2)))

def sub43 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  ((p.c43*_d^2 + (p.c44*4*_sy*_d + p.c53*5*_sx*_d)) + (p.c45*10*_sy^2 + (p.c54*20*_sx*_sy + p.c63*15*_sx^2)))

def sub52 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  ((p.c52*_d^2 + (p.c53*3*_sy*_d + p.c62*6*_sx*_d)) + (p.c54*6*_sy^2 + (p.c63*18*_sx*_sy + p.c72*21*_sx^2)))

def sub61 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  ((p.c61*_d^2 + (p.c62*2*_sy*_d + p.c71*7*_sx*_d)) + (p.c63*3*_sy^2 + (p.c72*14*_sx*_sy + p.c81*28*_sx^2)))

def sub70 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  ((p.c70*_d^2 + (p.c71*_sy*_d + p.c80*8*_sx*_d)) + (p.c72*_sy^2 + (p.c81*8*_sx*_sy + p.c90*36*_sx^2)))

def sub08 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  (p.c08*_d + (p.c09*9*_sy + p.c18*_sx))

def sub17 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  (p.c17*_d + (p.c18*8*_sy + p.c27*2*_sx))

def sub26 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  (p.c26*_d + (p.c27*7*_sy + p.c36*3*_sx))

def sub35 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  (p.c35*_d + (p.c36*6*_sy + p.c45*4*_sx))

def sub44 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  (p.c44*_d + (p.c45*5*_sy + p.c54*5*_sx))

def sub53 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  (p.c53*_d + (p.c54*4*_sy + p.c63*6*_sx))

def sub62 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  (p.c62*_d + (p.c63*3*_sy + p.c72*7*_sx))

def sub71 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  (p.c71*_d + (p.c72*2*_sy + p.c81*8*_sx))

def sub80 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  (p.c80*_d + (p.c81*_sy + p.c90*9*_sx))

def sub09 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  p.c09

def sub18 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  p.c18

def sub27 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  p.c27

def sub36 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  p.c36

def sub45 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  p.c45

def sub54 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  p.c54

def sub63 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  p.c63

def sub72 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  p.c72

def sub81 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  p.c81

def sub90 (p : Coeff) (_sx _sy _d : ℤ) : ℤ :=
  p.c90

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
   sub70 p sx sy d,
   sub08 p sx sy d,
   sub17 p sx sy d,
   sub26 p sx sy d,
   sub35 p sx sy d,
   sub44 p sx sy d,
   sub53 p sx sy d,
   sub62 p sx sy d,
   sub71 p sx sy d,
   sub80 p sx sy d,
   sub09 p sx sy d,
   sub18 p sx sy d,
   sub27 p sx sy d,
   sub36 p sx sy d,
   sub45 p sx sy d,
   sub54 p sx sy d,
   sub63 p sx sy d,
   sub72 p sx sy d,
   sub81 p sx sy d,
   sub90 p sx sy d⟩

def tail (p : Coeff) : ℤ :=
  (((((|p.c02| + (|p.c11| + |p.c20|)) + (|p.c03| + (|p.c12| + |p.c21|))) + ((|p.c30| + (|p.c04| + |p.c13|)) + ((|p.c22| + |p.c31|) + (|p.c40| + |p.c05|)))) + (((|p.c14| + (|p.c23| + |p.c32|)) + (|p.c41| + (|p.c50| + |p.c06|))) + ((|p.c15| + (|p.c24| + |p.c33|)) + ((|p.c42| + |p.c51|) + (|p.c60| + |p.c07|))))) + ((((|p.c16| + (|p.c25| + |p.c34|)) + (|p.c43| + (|p.c52| + |p.c61|))) + ((|p.c70| + (|p.c08| + |p.c17|)) + ((|p.c26| + |p.c35|) + (|p.c44| + |p.c53|)))) + (((|p.c62| + (|p.c71| + |p.c80|)) + (|p.c09| + (|p.c18| + |p.c27|))) + ((|p.c36| + (|p.c45| + |p.c54|)) + ((|p.c63| + |p.c72|) + (|p.c81| + |p.c90|))))))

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
  let f := supportLine x y D 1000 584 1000000000
  let g := supportLine x y D (-300) 0 39500
  let h := supportLine x y D (-300) 1570 500
  ⟨f.a+g.a+h.a,f.b+g.b+h.b,f.c+g.c+h.c⟩

def fits (p : Coeff) (K : ℤ) (x y d : ℤ) : Bool :=
  let h := lines x y (1000*d)
  let R := 10^49*(1000*d)
  decide (|K*h.b-R*p.c10|+|K*h.c-R*p.c01|+R*tail p < K*h.a-R*p.c00)

end Page.Affine.Box
