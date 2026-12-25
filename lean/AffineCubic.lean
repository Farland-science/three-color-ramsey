module

public import AffineThird

@[expose] public section

/-! The three column test is valid on the full ordered simplex. -/
open Finset Real
noncomputable section
namespace Page.Affine
open scoped Classical

structure PolynomialCertificate : Prop where
  cube : CubeClaim
  growth : GrowthClaim
  positive : Positive Col (fun x => Q (x 0) (x 1) (x 2) - qConst)

private theorem format_cube (c : PolynomialCertificate) (x : Rates)
    (hx : ∀ i, |x i| ≤ 500) (k : Col) :
    Q (x 0) (x 1) (x 2) < mainValue x k + ∑ i, commonValue x i := by
  simp only [mainValue, commonValue, average_shift_eq]
  exact c.cube x hx k

private theorem packed_nn (k : Fin 6) : 0 ≤ (bundle k).e := by
  apply bundle_all (fun a => 0 ≤ a.e) _ _ k
  · intro i
    exact mul_nonneg (by norm_num) (Real.exp_pos _).le
  · intro i
    exact mul_nonneg (by norm_num) (Real.exp_pos _).le

private theorem packed_range (k : Fin 6) (j : Col) :
    -(300/1000:ℝ) ≤ (bundle k).w j ∧ (bundle k).w j ≤ 1 := by
  apply bundle_all (fun a => -(300/1000:ℝ) ≤ a.w j ∧ a.w j ≤ 1) _ _ k
  · intro i
    simp only [lowAux,spread]
    split <;> norm_num
  · intro i
    simp only [highAux,spread]
    split <;> norm_num

theorem tri_envelope (cert : PolynomialCertificate) (b : Raw 3) (p : Rates) :
    AffineEnvelope (triTest b p) := by
  have htheta (i j : Col) : -(300/1000:ℝ) ≤ spread i 1 0.292 j ∧
      spread i 1 0.292 j ≤ 1 := by
    simp only [spread]; split <;> norm_num
  constructor
  · change 0 < qConst
    norm_num [qConst]
  · exact fun _ => Real.exp_pos _
  · exact fun i j => (htheta i j).1
  · exact packed_nn
  · exact fun k j => (packed_range k j).1
  · exact fun k j => (packed_range k j).2
  · exact fun i j => (htheta i j).2
  · exact cert.positive
  · intro x hx i
    change Q (x 0) (x 1) (x 2) ≤ coefficient i * Real.exp (dot (spread i 1 0.292) x) +
      (∑ k, (bundle k).e * Real.exp (dot (bundle k).w x)) + _
    rw [main_eq,paid_extra]
    exact (format_cube cert x hx i).le.trans
      (le_add_of_nonneg_right (mul_nonneg (by norm_num [tiny]) (Real.exp_pos _).le))
  · exact cert.growth

private theorem tri_charge (b : Raw 3) (p : Rates) (i : Col) :
    coefficient i * Real.exp (-b.a i + cost b.t p (spread i 1 0.292)) =
      Real.exp (0.292*0.075+(1-0.292)*shift i+
        (∑ j ∈ univ.erase i, b.t j*entropy (p j) 0.292)-
        (b.a i+b.t i*Real.log (p i))) := by
  rw [coefficient,spread_cost,triple_entropy_one,← Real.exp_add]
  apply congrArg Real.exp
  ring

private theorem extra_charge (b : Raw 3) (p : Rates) (i : Col) :
    (lowAux i).e * Real.exp (cost b.t p (lowAux i).w) +
    (highAux i).e * Real.exp (cost b.t p (highAux i).w) =
    Real.exp (-0.300*shift i + b.t i*entropy (p i) (-0.300))*
      (0.0000395+0.0000005*Real.exp (0.785*(0.075-shift i)+
        ∑ j ∈ univ.erase i, b.t j*entropy (p j) 0.785)) := by
  simp only [lowAux,highAux,spread_cost,triple_entropy_zero,mul_zero,sum_const_zero,add_zero]
  rw [mul_add (Real.exp _),mul_assoc (0.0000395:ℝ),← Real.exp_add,mul_comm (0.0000395:ℝ)]
  apply congrArg₂ (· + ·) rfl
  rw [mul_assoc (0.0000005:ℝ),← Real.exp_add,mul_left_comm (Real.exp _) (0.0000005:ℝ),
    ← Real.exp_add]
  apply congrArg ((0.0000005:ℝ) * ·)
  apply congrArg Real.exp
  ring

theorem tri_bill (b : Raw 3) (p : Rates) :
    let T := triTest b p
    bill T.a T.b T.t T.p T.z + (∑ k, T.e k * Real.exp (cost T.t T.p (T.w k))) =
    fee3 b p := by
  intro T
  change (∑ i, coefficient i * Real.exp (-b.a i +
    cost b.t p (spread i 1 0.292))) +
    (∑ k, (bundle k).e * Real.exp (cost b.t p (bundle k).w)) = _
  rw [bundle_sum (fun a => a.e * Real.exp (cost b.t p a.w)),← sum_add_distrib,fee3]
  exact sum_congr rfl fun i _ => congrArg₂ (·+·) (tri_charge b p i) (extra_charge b p i)

theorem tri_approved (cert : PolynomialCertificate) {p : Rates} {b : Raw 3}
    (hp : OrderedRegion p) (ha : ∀ i, 0 < b.a i) (ht : ∀ j, 0 < b.t j)
    (hs : ∑ j, b.t j < 14) (hf : fee3 b p + allowance < qConst) :
    AffineApproved (triTest b p) := by
  obtain ⟨hmax,h₂,h₁,hmin,_⟩ := hp
  unfold upper at hmax
  refine ⟨tri_envelope cert b p,Function.injective_id,ht,hs,?_,?_,ha,?_,?_,?_⟩
  · intro j
    change 24/100 < p j
    fin_cases j
    · change 24/100 < p 0; linarith only [h₁,h₂,hmin]
    · change 24/100 < p 1; linarith only [h₂,hmin]
    · change 24/100 < p 2; linarith only [hmin]
  · intro j
    change p j < 1
    fin_cases j
    · change p 0 < 1; linarith only [hmax]
    · change p 1 < 1; linarith only [h₁,hmax]
    · change p 2 < 1; linarith only [h₁,h₂,hmax]
  · intro j
    exact (mul_div_cancel₀ (b.a j) (ht j).ne').symm
  · intro i
    change spread i 1 0.292 i = 1
    exact ite_eq_left rfl
  · exact (congrArg (· + allowance) (tri_bill b p)).le.trans_lt hf

end Page.Affine
