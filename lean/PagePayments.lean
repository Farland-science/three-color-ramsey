module

public import PageGram

@[expose] public section

/-! The costs of the color and sign tilts. Restricting a color column
is legal because its matching tilt is one and the diagonal is zero. -/
open Finset Real Profile Filter
noncomputable section
namespace Page
open scoped Classical
namespace World
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    (P : World I V)

private theorem payment {v : V} (hv : P.Good v) (z K : I → ℝ)
    (hz : ∀ j, ((∃ c, z j = P.T.z c j ∧ K j = entropy (P.p j) (z j)) ∨
      (∃ a, z j = P.T.w a j ∧ K j = entropy (P.p j) (z j)) ∨
      (∃ b, z j = signed P.T.amp b ∧ K j = Real.log 2)))
    (hn : ∀ j y, 0 ≤ P.tilt v z j y) :
    P.pay (P.tilt v z) ≤ Real.exp ((∑ j, P.J j*K j) + 3*P.d) := by
  have hu : (∑ j, (P.J j * K j + P.d)) ≤ (∑ j, P.J j*K j) + 3*P.d := by
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast (card_le P.cert.approved))
      P.cert.pos.le)
  apply le_trans _ (Real.exp_le_exp.mpr hu)
  rw [Real.exp_sum]
  apply Finset.prod_le_prod₀
  · intro j _
    exact Real.rpow_nonneg ((P.ν j).ge_zero (fun y => Real.rpow_nonneg (hn j y) _)) _
  · intro j _
    rw [P.tariff_eq]
    obtain ⟨h₁,h₂⟩ := P.raw_bounds v j
    exact P.cert.tilt j (z j) (K j) (hz j) _ _ (P.degree_gt hv.1 j).le (P.degree_le v j)
      h₁ h₂ (P.degree_close hv j)

theorem regular_tilt {v : V} (hv : P.Good v) (c : Col) (j : I) (y : V) :
    0 ≤ P.tilt v (P.T.z c) j y :=
  P.tilt_nn hv _ j (Or.inl (P.cert.zguard c j))
    (P.cert.approved.zle c j) y

theorem color_payment {v : V} (hv : P.Good v) (c : Col) :
    P.pay (P.tilt v (P.T.z c)) ≤ testPrice P.T P.d c :=
  P.payment hv (P.T.z c) (fun j => entropy (P.p j) (P.T.z c j))
    (fun _ => Or.inl ⟨c,rfl,rfl⟩) (P.regular_tilt hv c)

theorem aux_tilt {v : V} (hv : P.Good v) (a : Fin 6) (j : I) (y : V) :
    0 ≤ P.tilt v (P.T.w a) j y :=
  P.tilt_nn hv _ j (Or.inl (P.cert.wguard a j)) (P.cert.approved.whi a j) y

theorem aux_payment {v : V} (hv : P.Good v) (a : Fin 6) :
    P.pay (P.tilt v (P.T.w a)) ≤ auxPrice P.T P.d a :=
  P.payment hv (P.T.w a) (fun j => entropy (P.p j) (P.T.w a j))
    (fun _ => Or.inr (Or.inl ⟨a,rfl,rfl⟩)) (P.aux_tilt hv a)

def signs (b : I → Bool) (j : I) := signed P.T.amp (b j)

theorem signed_tilt {v : V} (hv : P.Good v) (b : I → Bool) (j : I) (y : V) :
    0 ≤ P.tilt v (P.signs b) j y := by
  apply P.tilt_nn hv
  · right
    unfold signs signed
    split <;> simp only [abs_neg,abs_of_nonneg P.cert.approved.amplitude] <;> exact P.cert.span j
  · unfold signs signed
    split
    · exact P.cert.approved.norm.le
    · linarith only [P.cert.approved.amplitude]

theorem sign_payment {v : V} (hv : P.Good v) (b : I → Bool) :
    P.pay (P.tilt v (P.signs b)) ≤ signPrice P.T P.d := by
  apply (P.payment hv (P.signs b) (fun _ => Real.log 2)
    (fun j => Or.inr (Or.inr ⟨b j,rfl,rfl⟩)) (P.signed_tilt hv b)).trans
  rw [← sum_mul]
  exact Real.exp_le_exp.mpr (add_le_add
    (mul_le_mul_of_nonneg_right P.cert.total (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))) le_rfl)

theorem color_support (v : V) (c : Col) (j : I) (y : V)
    (hy : y ∉ cutColumns P.T P.χ P.Y v c j) :
    (P.ν j).w y = 0 ∨ P.tilt v (P.T.z c) j y = 0 := by
  by_cases hyn : y ∈ P.Y j
  · have hmatch : P.T.col j = c := by
      by_contra hn
      rw [cutColumns,ite_eq_right hn] at hy
      exact hy hyn
    subst c
    rw [cutColumns,ite_eq_left rfl] at hy
    have he : ¬ IsEdge P.χ (P.T.col j) v y := fun h => hy (mem_filter.mpr ⟨hyn,h⟩)
    have hz : P.bits j v y = 0 := ite_eq_right he
    right
    rw [tilt,P.cert.approved.matchTilt,centered,hz,zero_div]
    ring
  · exact Or.inl (P.cert.supp j y hyn)

theorem pivot_payment (transfer : TransferClaim) {v : V} (hv : P.Good v) (c : Col) :
    (∑ i ∈ near P.χ c v P.X, P.μ.w i * P.respon (P.tilt v (P.T.z c)) i) ≤
      Real.exp (-P.T.a c) * testPrice P.T P.d c := by
  have hx := P.live_mem hv.1
  have hu := transfer P.n P.M P.h P.X (near P.χ c v P.X) (cutColumns P.T P.χ P.Y v c)
    P.μ P.ν (P.tilt v (P.T.z c)) _ P.cert.npos P.cert.hpos P.Spos P.distrib
    (P.regular_tilt hv c) (P.color_support v c) (P.cert.pivot v hx c)
  exact hu.trans (mul_le_mul_of_nonneg_left (P.color_payment hv c) (Real.exp_pos _).le)

end World
end Page
