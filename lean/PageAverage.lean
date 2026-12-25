module

public import PageDiagonal

@[expose] public section

/-! Average first over rows at a fixed pivot and then over pivots. The
one weighted Gram lower bound concerns exactly the same retained rows. -/
open Finset Real Profile
noncomputable section
namespace Page
open scoped Classical
namespace World
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    (P : World I V)

def payColor (v i : V) := P.T.b (P.χ v i) * P.respon (P.tilt v (P.T.z (P.χ v i))) i

def payAux (v i : V) := ∑ a, P.T.e a * P.respon (P.tilt v (P.T.w a)) i

def paySigns (v i : V) := ∑ b : I → Bool, P.respon (P.tilt v (P.signs b)) i

theorem pointwise {v i : V} (hv : P.Good v) (hi : P.Good i) :
    P.T.Q (P.gram v i) ≤ Real.exp P.d * (P.payColor v i + P.payAux v i + P.T.buf * P.paySigns v i) := by
  unfold payColor payAux paySigns
  simp only [P.response_tent hv hi]
  exact P.cert.envelope (P.ratio i) (P.gram v i) (P.ratio_close hi) (P.χ v i)

private theorem colors (inp : Inputs) {v : V} (hv : P.Good v) :
    (∑ i ∈ P.F, P.μ.w i * P.payColor v i) ≤
      ∑ c, P.T.b c * ((Real.exp (-P.T.a c)+P.d) * testPrice P.T P.d c) := by
  calc
    _ = ∑ c : Col, ∑ i ∈ P.F with P.χ v i = c, P.μ.w i * P.payColor v i := by
      simp only [sum_filter]
      rw [sum_comm]
      simp
    _ ≤ _ := by
      apply sum_le_sum
      intro c _
      apply le_trans _ (mul_le_mul_of_nonneg_left (P.color_bound inp hv c)
        (P.cert.approved.bpos c).le)
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      rw [payColor,(mem_filter.mp hi).2,mul_left_comm]

private theorem aux_upper (inp : Inputs) {v : V} (hv : P.Good v) :
    (∑ i ∈ P.F, P.μ.w i * P.payAux v i) ≤ ∑ a, P.T.e a * auxPrice P.T P.d a := by
  simp only [payAux,mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro a _
  have hu := (P.transfer_all inp.transfer _ (P.aux_tilt hv a)).trans (P.aux_payment hv a)
  apply le_trans _ (mul_le_mul_of_nonneg_left hu (P.cert.approved.enn a))
  rw [Law.E,mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ P.F)
    (fun i _ _ => mul_nonneg (P.cert.approved.enn a)
      (mul_nonneg (P.μ.nonneg i) (P.response_nn _ i))))
  exact sum_le_sum (fun i _ => (mul_left_comm _ _ _).le)

private theorem signs_upper (inp : Inputs) {v : V} (hv : P.Good v) :
    (∑ i ∈ P.F, P.μ.w i * P.paySigns v i) ≤ 2^(Fintype.card I) * signPrice P.T P.d := by
  simp only [paySigns,mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ : I → Bool, signPrice P.T P.d := by
      apply sum_le_sum
      intro b _
      apply le_trans _ ((P.transfer_all inp.transfer _ (P.signed_tilt hv b)).trans
        (P.sign_payment hv b))
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun i _ _ => mul_nonneg (P.μ.nonneg i) (P.response_nn _ i))
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,card_univ]
      simp only [Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat,le_refl]

theorem pivot_upper (inp : Inputs) {v : V} (hv : P.Good v) :
    (∑ i ∈ P.F, P.μ.w i * P.T.Q (P.gram v i)) ≤ price P.T P.d := by
  calc
    _ ≤ ∑ i ∈ P.F, Real.exp P.d *
        (P.μ.w i * P.payColor v i + P.μ.w i * P.payAux v i + P.T.buf*(P.μ.w i * P.paySigns v i)) := by
      apply sum_le_sum
      intro i hi
      exact (mul_le_mul_of_nonneg_left (P.pointwise hv (P.memF.mp hi))
        (P.μ.nonneg i)).trans_eq (by ring)
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib,sum_add_distrib,← mul_sum,price,mul_assoc P.T.buf]
      exact mul_le_mul_of_nonneg_left (add_le_add
        (add_le_add (P.colors inp hv) (P.aux_upper inp hv))
        (mul_le_mul_of_nonneg_left (P.signs_upper inp hv) P.cert.approved.buffer)) (Real.exp_pos _).le

theorem price_nn : 0 ≤ price P.T P.d := by
  apply mul_nonneg (Real.exp_pos _).le
  apply add_nonneg
  · apply add_nonneg
    · exact sum_nonneg (fun c _ => mul_nonneg (P.cert.approved.bpos c).le
        (mul_nonneg (add_nonneg (Real.exp_pos _).le P.cert.pos.le) (Real.exp_pos _).le))
    · exact sum_nonneg (fun a _ => mul_nonneg (P.cert.approved.enn a) (Real.exp_pos _).le)
  · exact mul_nonneg (mul_nonneg P.cert.approved.buffer (by positivity)) (Real.exp_pos _).le

theorem upper (inp : Inputs) :
    (∑ v ∈ P.F, ∑ i ∈ P.F, P.μ.w v * P.μ.w i * P.T.Q (P.gram v i)) ≤ price P.T P.d := by
  have hl : ∑ v ∈ P.F, P.μ.w v ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => P.μ.nonneg i)).trans_eq P.μ.total
  apply le_trans _ (mul_le_of_le_one_left P.price_nn hl)
  rw [sum_mul]
  apply sum_le_sum
  intro v hv
  apply le_trans _ (mul_le_mul_of_nonneg_left (P.pivot_upper inp (P.memF.mp hv)) (P.μ.nonneg v))
  rw [mul_sum]
  exact sum_le_sum fun _ _ => (mul_assoc _ _ _).le

theorem lower (inp : Inputs) :
    P.T.C * (1-P.d)^2 ≤
      ∑ v ∈ P.F, ∑ i ∈ P.F, P.μ.w v * P.μ.w i * P.T.Q (P.gram v i) := by
  let w := fun i => if i ∈ P.F then P.μ.w i else 0
  have hm : 1-P.d ≤ ∑ i, w i := by
    simp only [w,← sum_filter,filter_mem_eq_inter,univ_inter]
    exact P.regular inp.transfer
  have hg := inp.grams P.T.C P.T.Q P.cert.approved.gram w P.coeff P.centered P.coeff_nn
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr P.cert.small.le) hm 2)
    P.cert.approved.ip.le).trans
  apply hg.trans
  change (∑ v, ∑ i, w v * w i * P.T.Q (P.gram v i)) ≤ _
  apply le_of_eq
  rw [← sum_subset (subset_univ P.F) (f:=fun v => ∑ i, w v * w i * P.T.Q (P.gram v i)) (by
    intro v _ hv
    simp only [w,ite_eq_right hv,zero_mul,sum_const_zero])]
  apply sum_congr rfl
  intro v hv
  rw [← sum_subset (subset_univ P.F) (f:=fun i => w v * w i * P.T.Q (P.gram v i)) (by
    intro i _ hi
    simp only [w,ite_eq_right hi,mul_zero,zero_mul])]
  apply sum_congr rfl
  intro i hi
  simp only [w,ite_eq_left hv,ite_eq_left hi]

include P in
theorem impossible (inp : Inputs) : False :=
  P.cert.margin.not_ge ((P.lower inp).trans (P.upper inp))

end World

theorem exclude (inp : Inputs) {I : Type} [Fintype I] [DecidableEq I]
    (T : Config I) (d τ : ℝ) (n : ℕ) : Exclusion T d τ n := by
  intro V _ _ χ X Y ν δ h
  exact (World.impossible (I:=I) (V:=V) ⟨T,χ,d,τ,n,X,Y,ν,δ,h⟩ inp)

end Page
