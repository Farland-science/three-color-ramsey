import AffData

/-!
Verified integer comparison of polynomials in three real variables.

An encoding substitutes B, B^10 and B^100.  To exclude carries (including
cancellation between signed digits) we track the total absolute coefficient
mass of a possibly uncollected expansion.  The expansion in this proof
is existential.  Only the integer encoding and four bounds are computed.
-/
noncomputable section
open Finset
namespace Page.Affine.Bernstein

private theorem no_carry {ι : Type} (B : ℕ) (s : Finset ι) (c : ι → ℤ) (n : ι → ℕ)
    (g : ℕ → ℝ) (k : ℕ) (hk : ∀ i ∈ s, n i < k) (hm : ∑ i ∈ s, |c i| < (B : ℤ))
    (hz : ∑ i ∈ s, c i * (B : ℤ) ^ n i = 0) :
    ∑ i ∈ s, (c i : ℝ) * g (n i) = 0 := by
  induction k generalizing s n g with
  | zero =>
    have hs : s = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi => (Nat.not_lt_zero _ (hk i hi))
    rw [hs, sum_empty]
  | succ k ih =>
    let u := s.filter fun i => n i = 0
    let v := s.filter fun i => ¬ n i = 0
    have split {R : Type} [AddCommMonoid R] (f : ι → R) :
        ∑ i ∈ s, f i = (∑ i ∈ u, f i) + ∑ i ∈ v, f i :=
      (sum_filter_add_sum_filter_not s (fun i => n i = 0) f).symm
    have small (w : Finset ι) (hw : w ⊆ s) : ∑ i ∈ w, |c i| < (B : ℤ) :=
      lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg hw fun i _ _ => abs_nonneg _) hm
    have low : |∑ i ∈ u, c i| < (B : ℤ) :=
      lt_of_le_of_lt (abs_sum_le_sum_abs _ _) (small u (filter_subset _ _))
    have step (i) (hi : i ∈ v) : n i - 1 + 1 = n i :=
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (mem_filter.mp hi).2)
    have hs : (∑ i ∈ u, c i) + (∑ i ∈ v, c i * (B : ℤ) ^ (n i - 1)) * B = 0 := by
      rw [split] at hz
      rw [← hz, sum_mul]
      congr 1
      · exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2, pow_zero, mul_one]
      · exact sum_congr rfl fun i hi => by rw [mul_assoc, ← pow_succ, step i hi]
    have zero : ∑ i ∈ u, c i = 0 := by
      have hd : (B : ℤ) ∣ ∑ i ∈ u, c i := by
        refine ⟨-(∑ i ∈ v, c i * (B : ℤ) ^ (n i - 1)), ?_⟩
        rw [mul_neg, mul_comm]
        exact eq_neg_of_add_eq_zero_left hs
      by_contra hn
      have hl := Int.natAbs_le_of_dvd_ne_zero hd hn
      rw [← Int.natCast_natAbs] at low
      exact (not_lt_of_ge hl) (Int.ofNat_lt.mp low)
    have rem : ∑ i ∈ v, c i * (B : ℤ) ^ (n i - 1) = 0 := by
      rw [zero, zero_add] at hs
      exact (mul_eq_zero.mp hs).resolve_right (ne_of_gt ((abs_nonneg _).trans_lt low))
    rw [split]
    have hl : ∑ i ∈ u, (c i : ℝ) * g (n i) = 0 := by
      calc
        _ = ∑ i ∈ u, (c i : ℝ) * g 0 :=
          sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
        _ = 0 := by rw [← sum_mul, ← Int.cast_sum, zero, Int.cast_zero, zero_mul]
    rw [hl, zero_add]
    have hk' (i) (hi : i ∈ v) : n i - 1 < k := by
      have := hk i (mem_filter.mp hi).1
      have := step i hi
      omega
    exact (sum_congr rfl fun i hi => congrArg ((c i : ℝ) * ·) (congrArg g (step i hi).symm)).trans
      (ih v (fun i => n i - 1) (fun j => g (j+1)) hk' (small v (filter_subset _ _)) rem)

private def base : ℕ := 2^224

private structure Mon where
  a : ℕ
  t : ℕ
  e : ℕ
  c : ℤ

private def Mon.idx (m : Mon) := m.a + 10*m.t + 100*m.e
private def Mon.pack (m : Mon) : ℤ := m.c * (base : ℤ)^m.idx
private def Mon.value (m : Mon) (x y z : ℝ) : ℝ := m.c * x^m.a * y^m.t * z^m.e
private def Mon.prod (m n : Mon) : Mon := ⟨m.a+n.a, m.t+n.t, m.e+n.e, m.c*n.c⟩

private theorem Mon.prod_pack (m n : Mon) : (m.prod n).pack = m.pack * n.pack := by
  have h : (m.prod n).idx = m.idx + n.idx := by unfold idx prod; simp only; omega
  rw [pack, h, pow_add, pack, pack]
  change m.c*n.c * _ = _
  ring

private theorem Mon.prod_value (m n : Mon) (x y z : ℝ) :
    (m.prod n).value x y z = m.value x y z * n.value x y z := by
  simp only [value, prod, pow_add, Int.cast_mul]
  ring

structure Code where
  a : ℕ
  t : ℕ
  e : ℕ
  mass : ℤ
  key : ℤ

private def Valid (p : Code) (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (m : ι → Mon),
    (∀ i, (m i).a ≤ p.a ∧ (m i).t ≤ p.t ∧ (m i).e ≤ p.e) ∧
    (∑ i, |(m i).c|) = p.mass ∧ (∑ i, (m i).pack) = p.key ∧
    ∀ x y z, (∑ i, (m i).value x y z) = f x y z

private theorem Valid.zero {p : Code} {f : ℝ → ℝ → ℝ → ℝ} (hp : Valid p f)
    (ha : p.a < 10) (ht : p.t < 10) (he : p.e < 10)
    (hm : p.mass < (base : ℤ)) (hz : p.key = 0) (x y z : ℝ) : f x y z = 0 := by
  obtain ⟨ι, inst, m, h, hmass, hkey, hval⟩ := hp
  let g (i : ℕ) : ℝ := x^(i%10)*y^(i/10%10)*z^(i/100)
  have hi (i : ι) : (m i).idx < 1000 := by
    have := h i
    unfold Mon.idx
    omega
  rw [← hval]
  refine Eq.trans ?_ (no_carry base univ (fun i => (m i).c) (fun i => (m i).idx)
    g 1000 (fun i _ => hi i) (hmass.trans_lt hm) (hkey.trans hz))
  refine sum_congr rfl fun i _ => ?_
  have := h i
  have h1 : (m i).idx%10 = (m i).a := by unfold Mon.idx; omega
  have h2 : (m i).idx/10%10 = (m i).t := by unfold Mon.idx; omega
  have h3 : (m i).idx/100 = (m i).e := by unfold Mon.idx; omega
  simp only [Mon.value, g, h1, h2, h3, mul_assoc]

private def single (m : Mon) : Code := ⟨m.a, m.t, m.e, |m.c|, m.pack⟩

private def add (p q : Code) : Code :=
  ⟨max p.a q.a, max p.t q.t, max p.e q.e, p.mass+q.mass, p.key+q.key⟩

private def mul (p q : Code) : Code :=
  ⟨p.a+q.a, p.t+q.t, p.e+q.e, p.mass*q.mass, p.key*q.key⟩

private theorem Valid.congr {p : Code} {f g : ℝ → ℝ → ℝ → ℝ} (hp : Valid p f)
    (h : ∀ x y z, f x y z = g x y z) : Valid p g := by
  exact (show f = g from funext fun x => funext fun y => funext fun z => h x y z) ▸ hp

private theorem single_valid (m : Mon) : Valid (single m) m.value := by
  refine ⟨Unit, inferInstance, fun _ => m, ?_, ?_, ?_, ?_⟩ <;> simp [single]

private theorem add_valid {p q : Code} {f g : ℝ → ℝ → ℝ → ℝ} (hp : Valid p f) (hq : Valid q g) :
    Valid (add p q) (fun x y z => f x y z + g x y z) := by
  obtain ⟨ι, _, m, hm, hmass, hkey, hval⟩ := hp
  obtain ⟨κ, _, n, hn, hmass', hkey', hval'⟩ := hq
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim m n, ?_, ?_, ?_, ?_⟩
  · rintro (i | j)
    · obtain ⟨ha, ht, he⟩ := hm i
      exact ⟨le_max_of_le_left ha, le_max_of_le_left ht, le_max_of_le_left he⟩
    · obtain ⟨ha, ht, he⟩ := hn j
      exact ⟨le_max_of_le_right ha, le_max_of_le_right ht, le_max_of_le_right he⟩
  · rw [Fintype.sum_sum_type]
    exact congrArg₂ (· + ·) hmass hmass'
  · rw [Fintype.sum_sum_type]
    exact congrArg₂ (· + ·) hkey hkey'
  · intro x y z
    rw [Fintype.sum_sum_type]
    exact congrArg₂ (· + ·) (hval x y z) (hval' x y z)

private theorem mul_valid {p q : Code} {f g : ℝ → ℝ → ℝ → ℝ} (hp : Valid p f) (hq : Valid q g) :
    Valid (mul p q) (fun x y z => f x y z * g x y z) := by
  obtain ⟨ι, _, m, hm, hmass, hkey, hval⟩ := hp
  obtain ⟨κ, _, n, hn, hmass', hkey', hval'⟩ := hq
  refine ⟨ι × κ, inferInstance, fun ij => (m ij.1).prod (n ij.2), ?_, ?_, ?_, ?_⟩
  · rintro ⟨i, j⟩
    obtain ⟨ha, ht, he⟩ := hm i
    obtain ⟨ha', ht', he'⟩ := hn j
    exact ⟨Nat.add_le_add ha ha', Nat.add_le_add ht ht', Nat.add_le_add he he'⟩
  · rw [Fintype.sum_prod_type]
    simp only [Mon.prod, abs_mul, ← mul_sum, ← sum_mul, hmass, hmass', mul]
  · rw [Fintype.sum_prod_type]
    simp only [Mon.prod_pack, ← mul_sum, ← sum_mul, hkey, hkey', mul]
  · intro x y z
    rw [Fintype.sum_prod_type]
    simp only [Mon.prod_value, ← mul_sum, ← sum_mul, hval, hval']

private def powers (p : Code) (n : ℕ) := Nat.repeat (mul p) n (single ⟨0,0,0,1⟩)

private theorem powers_valid {p : Code} {f : ℝ → ℝ → ℝ → ℝ} (hp : Valid p f) (n : ℕ) :
    Valid (powers p n) (fun x y z => f x y z ^ n) := by
  induction n with
  | zero =>
    exact (single_valid ⟨0,0,0,1⟩).congr fun x y z => by simp [Mon.value]
  | succ n ih =>
    exact (mul_valid hp ih).congr fun x y z => by rw [pow_succ']

/-- A polynomial with its checked integer encoding and a common denominator. -/
structure Packed where
  val : ℝ → ℝ → ℝ → ℝ
  num : Code
  den : ℕ
  pos : 0 < den
  valid : Valid num (fun x y z => den * val x y z)

namespace Packed
def X : Packed := ⟨fun x _ _ => x, single ⟨1,0,0,1⟩, 1, by decide,
  (single_valid _).congr fun x y z => by simp [Mon.value]⟩
def Y : Packed := ⟨fun _ y _ => y, single ⟨0,1,0,1⟩, 1, by decide,
  (single_valid _).congr fun x y z => by simp [Mon.value]⟩
def Z : Packed := ⟨fun _ _ z => z, single ⟨0,0,1,1⟩, 1, by decide,
  (single_valid _).congr fun x y z => by simp [Mon.value]⟩
def int (k : ℤ) : Packed := ⟨fun _ _ _ => (k : ℝ), single ⟨0,0,0,k⟩, 1, by decide,
  (single_valid _).congr fun x y z => by simp [Mon.value]⟩
def nat (k : ℕ) : Packed := ⟨fun _ _ _ => (k : ℝ), (int k).num, 1, by decide,
  (int k).valid.congr fun x y z => by simp [int]⟩

instance : OfNat Packed 0 := ⟨⟨fun _ _ _ => 0, (nat 0).num, 1, by decide,
  (nat 0).valid.congr fun x y z => by simp [nat]⟩⟩
instance : OfNat Packed 1 := ⟨⟨fun _ _ _ => 1, (nat 1).num, 1, by decide,
  (nat 1).valid.congr fun x y z => by simp [nat]⟩⟩
instance (k : ℕ) [k.AtLeastTwo] : OfNat Packed k :=
  ⟨⟨fun _ _ _ => OfNat.ofNat k, (nat k).num, 1, by decide,
    (nat k).valid.congr fun _ _ _ => congrArg ((↑(1:ℕ) : ℝ) * ·) Nat.cast_ofNat⟩⟩

instance : Mul Packed :=
  ⟨fun p q => ⟨fun x y z => p.val x y z * q.val x y z, mul p.num q.num, p.den*q.den,
    Nat.mul_pos p.pos q.pos, (mul_valid p.valid q.valid).congr fun x y z => by
      rw [Nat.cast_mul]
      ring⟩⟩

instance : Pow Packed ℕ :=
  ⟨fun p n => ⟨fun x y z => p.val x y z ^ n, powers p.num n, p.den^n, pow_pos p.pos n,
    (powers_valid p.valid n).congr fun x y z => by rw [Nat.cast_pow, mul_pow]⟩⟩

private def scale (p : Packed) (d : ℕ) := mul (nat (d/p.den)).num p.num

private theorem scale_valid (p : Packed) (d : ℕ) (h : p.den ∣ d) :
    Valid (scale p d) (fun x y z => d * p.val x y z) := by
  refine (mul_valid (nat (d/p.den)).valid p.valid).congr fun x y z => ?_
  simp only [nat, Nat.cast_one, one_mul, ← mul_assoc, ← Nat.cast_mul, Nat.div_mul_cancel h]

instance : Add Packed :=
  ⟨fun p q =>
    let d := Nat.lcm p.den q.den
    ⟨fun x y z => p.val x y z + q.val x y z, add (scale p d) (scale q d), d,
      Nat.lcm_pos p.pos q.pos,
      (add_valid (scale_valid p d (Nat.dvd_lcm_left _ _))
        (scale_valid q d (Nat.dvd_lcm_right _ _))).congr fun x y z => by rw [mul_add]⟩⟩

instance : Sub Packed :=
  ⟨fun p q =>
    let r := p + int (-1) * q
    ⟨fun x y z => p.val x y z - q.val x y z, r.num, r.den, r.pos, r.valid.congr fun x y z => by
      change (r.den : ℝ) * (p.val x y z + (↑(-1:ℤ) : ℝ) * q.val x y z) = _
      simp [sub_eq_add_neg]⟩⟩

def divNat (p : Packed) (k : ℕ) (hk : 0 < k) : Packed :=
  ⟨fun x y z => p.val x y z / (k : ℝ), p.num, p.den * k, Nat.mul_pos p.pos hk,
    p.valid.congr fun x y z => by
      rw [Nat.cast_mul, mul_assoc, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hk.ne')]⟩

/-- Change only the notation for the real value, retaining the checked code. -/
def withVal (p : Packed) (f : ℝ → ℝ → ℝ → ℝ) (h : ∀ x y z, p.val x y z = f x y z) : Packed :=
  ⟨f, p.num, p.den, p.pos, p.valid.congr fun x y z => congrArg ((p.den : ℝ) * ·) (h x y z)⟩

private def diff (p q : Packed) := (p - q).num
def check (p q : Packed) : Bool :=
  let d := diff p q
  decide (d.a < 10 ∧ d.t < 10 ∧ d.e < 10 ∧ d.mass < (base : ℤ) ∧ d.key = 0)

theorem sound (p q : Packed) (h : check p q = true) (x y z : ℝ) :
    p.val x y z = q.val x y z := by
  obtain ⟨ha, ht, he, hm, hz⟩ := of_decide_eq_true h
  have hzero := (p-q).valid.zero ha ht he hm hz x y z
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left
    (Nat.cast_ne_zero.mpr (p-q).pos.ne'))

end Packed
end Page.Affine.Bernstein
