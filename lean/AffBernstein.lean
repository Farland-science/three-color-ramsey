module

public import AffData
public import AffBernsteinPack

@[expose] public section

/-! Degree-nine Bernstein reduction for the three affine slices. -/
open Finset
noncomputable section
namespace Page.Affine

def bernsteinWeight (e : ℝ) (i : Fin 10) : ℝ :=
  (Nat.choose 9 i.val : ℝ) * e^i.val * (1-e)^(9-i.val)

private theorem weight_nonneg {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1) (i : Fin 10) :
    0 ≤ bernsteinWeight e i := by
  unfold bernsteinWeight
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h0 _))
    (pow_nonneg (sub_nonneg.mpr h1) _)

private theorem sum_weight (e : ℝ) : ∑ i, bernsteinWeight e i = 1 := by
  have h := add_pow e (1-e) 9
  rw [Finset.sum_range, add_comm e, sub_add_cancel, one_pow] at h
  refine Eq.trans ?_ h.symm
  exact sum_congr rfl fun i _ => by rw [bernsteinWeight, mul_assoc, mul_comm]

private def mix (o : Fin 3) (a t e : ℝ) := ∑ i, face o i a t * bernsteinWeight e i

private theorem mix_lt (cert : FacesClaim) (o : Fin 3) (a t e : ℝ)
    (ha : -512 ≤ a) (hat : a ≤ t) (ht : t ≤ 512) (he : 0 ≤ e) (he' : e ≤ 1) :
    mix o a t e < rhs a t := by
  have hw := weight_nonneg he he'
  obtain ⟨j, hj, hn⟩ := exists_ne_zero_of_sum_ne_zero ((sum_weight e).trans_ne one_ne_zero)
  calc
    mix o a t e < ∑ i, rhs a t * bernsteinWeight e i :=
      sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_right (cert o i a t ha hat ht).le (hw i))
        ⟨j, hj, mul_lt_mul_of_pos_right (cert o j a t ha hat ht) (lt_of_le_of_ne' (hw j) hn)⟩
    _ = rhs a t := by rw [← mul_sum, sum_weight, mul_one]

namespace Bernstein

open Packed

/-- Keep the notation for a division in AffData with its checked natural denominator. -/
private def divBy (p : Packed) (r : ℝ) (k : ℕ) (h : (k : ℝ) = r) (hk : 0 < k) : Packed :=
  let q := p.divNat k hk
  q.withVal (fun x y z => p.val x y z / r) (fun x y z => by rw [← h]; rfl)

-- Reducing the shift before raising it to powers keeps the common denominator small.
private def shift : Packed :=
  let q := (3 : Packed).divNat 40 (by decide)
  q.withVal (fun _ _ _ => 0.075) (fun x y z => by
    change 3 / (↑(40 : ℕ) : ℝ) = _
    norm_num)

private def qTerm (x y z : Packed) (i j k : ℕ) (n : Packed) :=
  divBy n (2*10^20) (2*10^20) (by norm_num) (by decide) * x^i * (y^j*z^k + y^k*z^j)

-- Both addition trees mirror AffData. Their real projections are checked by rfl.
private def poly (x y z : Packed) : Packed :=
  divBy 73667037281372667904 (10^20) (10^20) (by norm_num) (by decide) +
  ((((((qTerm x y z 0 1 0 71285121760390676480 +
    qTerm x y z 1 0 0 33777452802232094720) +
    (qTerm x y z 0 1 1 25482550045447467008 +
    qTerm x y z 1 1 0 46979404564614275072)) +
    ((qTerm x y z 0 2 1 2025120792633859584 +
    qTerm x y z 0 3 0 963694559072852736) +
    (qTerm x y z 1 1 1 25520576052895154176 +
    qTerm x y z 1 2 0 1639984583316120320))) +
    (((qTerm x y z 2 1 0 1302141405241175808 +
    qTerm x y z 3 0 0 516085179919034880) +
    (qTerm x y z 1 2 1 7214101768713740288 +
    qTerm x y z 2 1 1 3183947643564846080)) +
    ((qTerm x y z 0 4 1 59495258580131352 +
    qTerm x y z 1 2 2 833584051102392320) +
    (qTerm x y z 1 4 0 42884190220452184 +
    (qTerm x y z 2 2 1 1567158081366952192 +
    qTerm x y z 4 1 0 62734146333786448))))) +
    ((((qTerm x y z 1 3 2 89341242765072320 +
    qTerm x y z 2 3 1 110755895788500608) +
    (qTerm x y z 3 2 1 101944495118287312 +
    qTerm x y z 1 3 3 310789866034968)) +
    ((qTerm x y z 1 5 1 2228462586565885 +
    qTerm x y z 1 6 0 16790324782821) +
    (qTerm x y z 2 3 2 6261322601446457 +
    qTerm x y z 5 1 1 1233893572307036))) +
    (((qTerm x y z 0 5 3 94193468937948 +
    qTerm x y z 0 7 1 12085610613132) +
    (qTerm x y z 1 4 3 340103629628735 +
    qTerm x y z 1 5 2 238336183856835)) +
    ((qTerm x y z 1 6 1 161329086274366 +
    qTerm x y z 1 7 0 11598635013604) +
    (qTerm x y z 2 4 2 306220107864943 +
    (qTerm x y z 3 4 1 55183956462817 +
    qTerm x y z 3 5 0 80840720387508)))))) +
    (((((qTerm x y z 4 2 2 153152692692285 +
    qTerm x y z 4 3 1 87741828880833) +
    (qTerm x y z 5 2 1 94402074199659 +
    qTerm x y z 5 3 0 94310776122124)) +
    ((qTerm x y z 6 1 1 85677827570832 +
    qTerm x y z 7 1 0 12840257519875) +
    (qTerm x y z 0 5 4 5003672323874 +
    qTerm x y z 0 6 3 1750486906606))) +
    (((qTerm x y z 0 7 2 1670819713939 +
    qTerm x y z 0 8 1 108415060263) +
    (qTerm x y z 0 9 0 28963267851 +
    qTerm x y z 1 4 4 19482764948574)) +
    ((qTerm x y z 1 5 3 34110317542939 +
    qTerm x y z 1 6 2 13126326079765) +
    (qTerm x y z 1 8 0 101719609094 +
    (qTerm x y z 2 4 3 122451813160669 +
    qTerm x y z 2 5 2 44364663552926))))) +
    ((((qTerm x y z 2 6 1 9874246744709 +
    qTerm x y z 2 7 0 1257948389979) +
    (qTerm x y z 3 3 3 39360954795288 +
    qTerm x y z 3 4 2 100624875608301)) +
    ((qTerm x y z 3 5 1 27897000266547 +
    qTerm x y z 3 6 0 2428584184499) +
    (qTerm x y z 4 3 2 76363100530236 +
    (qTerm x y z 4 4 1 24916090570200 +
    qTerm x y z 4 5 0 3375105190579)))) +
    (((qTerm x y z 5 2 2 13117593748425 +
    qTerm x y z 5 3 1 19712933314269) +
    (qTerm x y z 5 4 0 3863726658244 +
    qTerm x y z 6 2 1 6166909094430)) +
    ((qTerm x y z 6 3 0 1897735944279 +
    qTerm x y z 7 1 1 637620209154) +
    (qTerm x y z 7 2 0 760833587203 +
    (qTerm x y z 8 1 0 243768553251 +
    qTerm x y z 9 0 0 12193001675)))))))

private def bTerm (x y : Packed) (i j : ℕ) (k : ℤ) := int k * x^i * y^j

private def bivar (p : Coeff) (x y : Packed) : Packed :=
  (((((bTerm x y 0 0 p.c00 +
    (bTerm x y 0 1 p.c01 +
    bTerm x y 1 0 p.c10)) +
    (bTerm x y 0 2 p.c02 +
    (bTerm x y 1 1 p.c11 +
    bTerm x y 2 0 p.c20))) +
    ((bTerm x y 0 3 p.c03 +
    (bTerm x y 1 2 p.c12 +
    bTerm x y 2 1 p.c21)) +
    ((bTerm x y 3 0 p.c30 +
    bTerm x y 0 4 p.c04) +
    (bTerm x y 1 3 p.c13 +
    bTerm x y 2 2 p.c22)))) +
    (((bTerm x y 3 1 p.c31 +
    (bTerm x y 4 0 p.c40 +
    bTerm x y 0 5 p.c05)) +
    ((bTerm x y 1 4 p.c14 +
    bTerm x y 2 3 p.c23) +
    (bTerm x y 3 2 p.c32 +
    bTerm x y 4 1 p.c41))) +
    ((bTerm x y 5 0 p.c50 +
    (bTerm x y 0 6 p.c06 +
    bTerm x y 1 5 p.c15)) +
    ((bTerm x y 2 4 p.c24 +
    bTerm x y 3 3 p.c33) +
    (bTerm x y 4 2 p.c42 +
    bTerm x y 5 1 p.c51))))) +
    ((((bTerm x y 6 0 p.c60 +
    (bTerm x y 0 7 p.c07 +
    bTerm x y 1 6 p.c16)) +
    ((bTerm x y 2 5 p.c25 +
    bTerm x y 3 4 p.c34) +
    (bTerm x y 4 3 p.c43 +
    bTerm x y 5 2 p.c52))) +
    ((bTerm x y 6 1 p.c61 +
    (bTerm x y 7 0 p.c70 +
    bTerm x y 0 8 p.c08)) +
    ((bTerm x y 1 7 p.c17 +
    bTerm x y 2 6 p.c26) +
    (bTerm x y 3 5 p.c35 +
    bTerm x y 4 4 p.c44)))) +
    (((bTerm x y 5 3 p.c53 +
    (bTerm x y 6 2 p.c62 +
    bTerm x y 7 1 p.c71)) +
    ((bTerm x y 8 0 p.c80 +
    bTerm x y 0 9 p.c09) +
    (bTerm x y 1 8 p.c18 +
    bTerm x y 2 7 p.c27))) +
    ((bTerm x y 3 6 p.c36 +
    (bTerm x y 4 5 p.c45 +
    bTerm x y 5 4 p.c54)) +
    ((bTerm x y 6 3 p.c63 +
    bTerm x y 7 2 p.c72) +
    (bTerm x y 8 1 p.c81 +
    bTerm x y 9 0 p.c90))))))

private theorem poly_val (p q r : Packed) (x y z : ℝ) :
    (poly p q r).val x y z = Q (p.val x y z) (q.val x y z) (r.val x y z) := by
  rfl

private theorem bivar_val (c : Coeff) (p q : Packed) (x y z : ℝ) :
    (bivar c p q).val x y z = eval c (p.val x y z) (q.val x y z) := by
  rfl

private def packedSlice (o : Fin 3) : Packed :=
  let y := X + ((if o = 2 then (1 : Packed) else 0) + Z) * (Y-X)
  let z := 2*Y-y
  if o = 0 then poly (X-shift) y z else poly (y-shift) X z

private theorem slice_val (o : Fin 3) (a t e : ℝ) :
    (packedSlice o).val a t e = slice o a t e := by
  by_cases h : o = 0 <;> by_cases h' : o = 2 <;>
    simp only [packedSlice, slice, h, h', ite_true, ite_false, poly_val] <;> rfl

private theorem den_pos (o : Fin 3) (i : Fin 10) : 0 < (faceData o i).1 := by
  fin_cases o <;> fin_cases i <;> decide +kernel

private def packedFace (o : Fin 3) (i : Fin 10) : Packed :=
  (bivar (faceData o i).2
    (divBy X 512 512 (by norm_num) (by decide))
    (divBy Y 512 512 (by norm_num) (by decide))).divNat (faceData o i).1 (den_pos o i)

private theorem face_val (o : Fin 3) (i : Fin 10) (a t e : ℝ) :
    (packedFace o i).val a t e = face o i a t := by
  unfold packedFace divNat
  simp only [bivar_val]
  rfl

-- Only the sum needs to be unrolled. Both sides use Nat.choose directly.
private def total (f : Fin 10 → Packed) : Packed :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9

private theorem total_val (f : Fin 10 → Packed) (a t e : ℝ) :
    (total f).val a t e = ∑ i, (f i).val a t e := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_eight]
  rfl

private def packedMix (o : Fin 3) : Packed :=
  total fun i => packedFace o i * (nat (Nat.choose 9 i.val) * Z^i.val * (1-Z)^(9-i.val))

private theorem mix_val (o : Fin 3) (a t e : ℝ) :
    (packedMix o).val a t e = mix o a t e := by
  rw [packedMix, total_val, mix]
  exact sum_congr rfl fun i _ => congrArg (· * bernsteinWeight e i) (face_val o i a t e)

-- Three exact integer checks, including both copies of each shared endpoint.
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private theorem checked (o : Fin 3) : check (packedSlice o) (packedMix o) = true := by
  fin_cases o <;> decide +kernel

end Bernstein

open Bernstein in
/-- Polynomial identity valid for arbitrary real arguments. -/
theorem slice_eq_bernstein (o : Fin 3) (a t e : ℝ) :
    slice o a t e = ∑ i, face o i a t * bernsteinWeight e i := by
  exact (slice_val o a t e).symm.trans
    ((Packed.sound _ _ (checked o) a t e).trans (mix_val o a t e))

/-- Each strict slice bound follows from its ten strict face bounds. -/
theorem bernstein (cert : FacesClaim) : SliceClaim := by
  intro o a t e ha hat ht he he'
  rw [slice_eq_bernstein]
  exact mix_lt cert o a t e ha hat ht he he'

end Page.Affine
