module

public import AffineCycle

@[expose] public section

open Finset Real
namespace Page.Affine

abbrev Data := ℕ → Col → ℕ

def unit : ℕ := 10^14
noncomputable def val (n : ℕ) : ℝ := (n:ℝ)/10^14
noncomputable def realBook (s : Data) : Book := fun i j => val (s i j)

def orient (code : ℕ) : Col → Col :=
  match code % 6 with
  | 0 => ![0,1,2]
  | 1 => ![0,2,1]
  | 2 => ![1,0,2]
  | 3 => ![1,2,0]
  | 4 => ![2,0,1]
  | _ => ![2,1,0]

def select (s : Data) (r : ℕ) (c : Col) : ℕ :=
  s (r/6) (orient r c)

structure Blend where
  ref : Col → ℕ
  weight : Col → ℕ

def Blend.mass (b : Blend) := b.weight 0+b.weight 1+b.weight 2

def Blend.cost (b : Blend) (s : Data) (c : Col) :=
  b.weight 0*select s (b.ref 0) c +
  b.weight 1*select s (b.ref 1) c +
  b.weight 2*select s (b.ref 2) c

noncomputable def Blend.mix (b : Blend) : Mix :=
  ⟨b.ref,fun j => (b.weight j:ℝ)/10^28⟩

structure Raw (m : ℕ) where
  prev : ℕ
  aux : ℕ
  comb : Fin m → Blend
  price : Col → ℕ

noncomputable def Raw.t {m : ℕ} (r : Raw m) (j : Fin m) :=
  ((r.comb j).mass:ℝ)/10^28

noncomputable def Raw.a {m : ℕ} (r : Raw m) (c : Col) :=
  (r.price c:ℝ)/10^42

def fixedCol {m : ℕ} (hm : m ≤ 3) (j : Fin m) : Col := Fin.castLE hm j

def rawFee {m : ℕ} (s : Data) (r : Raw m) (c : Col) :=
  r.price c + r.aux * unit * s r.prev c +
    (∑ j : Fin m, if j.val = c.val then 0 else (r.comb j).cost s c)

def verifyMix {m : ℕ} (s : Data) (n i : ℕ) (r : Raw m) :=
  decide (r.prev < n) &&
  decide (∀ j, 0 < (r.comb j).mass ∧ ∀ k, (r.comb j).ref k < 6*n) &&
  decide (∀ c : Col, 0 < r.price c ∧
    rawFee s r c ≤ (unit^2 + r.aux*unit + ∑ j, (r.comb j).mass) * s i c) &&
  decide (∀ j : Fin m, ∀ c : Col, j.val = c.val → (r.comb j).cost s c ≤ r.price c)

def Authorized {m : ℕ} (s : Data) (n i : ℕ) (r : Raw m) (hm : m ≤ 3) :=
  (∀ c, 0 < r.a c) ∧ (∀ j, 0 < r.t j) ∧
    Balanced (realBook s) n (realBook s i) (fixedCol hm) r.t r.a

def MixClaim : Prop :=
  ∀ {m : ℕ} (s : Data) (n i : ℕ) (r : Raw m) (hm : m ≤ 3),
    verifyMix s n i r = true → Authorized s n i r hm

end Page.Affine

section
attribute [local simp] Page.Affine.val Page.Affine.Raw.a Page.Affine.Raw.t
  Page.Affine.realBook Page.Affine.Blend.mass Page.Affine.Blend.cost
private alias fixedColCongruence := Page.Affine.fixedCol.congr_simp
end
