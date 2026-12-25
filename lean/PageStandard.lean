module

public import PageAim

@[expose] public section

/-! The fixed signed buffer in the final three-color comparison is a
special case of the configurable comparison, at total weight below 14. -/
open Finset Real Profile
noncomputable section
namespace Page
open scoped Classical

theorem standard (base : Common) (env : AffineEnvelopeClaim) : Standard := by
  intro I _ _ T ha
  have hsize : Fintype.card I ≤ 3 := by
    simpa only [Col,Fintype.card_fin] using Fintype.card_le_of_injective T.col ha.inj
  apply base T tiny (20/100) 14
  refine ⟨ha.inj,ha.ip,ha.bpos,ha.enn,
    fun c j => Or.inr ⟨ha.pmin j,ha.zpos c j⟩,
    fun c j => Or.inr ⟨ha.pmin j,ha.wlo c j⟩,ha.zle,ha.whi,ha.gram,
    ha.tpos,ha.total,fun j => lt_trans (by norm_num) (ha.pmin j),
    ha.pmax,ha.apos,ha.matchPrice,ha.matchTilt,by norm_num [tiny],by norm_num,
    (fun j => lt_trans (by norm_num) (ha.pmin j)),by norm_num,?_,?_⟩
  · simpa only [Powers,signed,signTilt,neg_div] using env T hsize ha.toAffineEnvelope
  have hn : (2:ℝ)^(Fintype.card I) ≤ 8 := by
    apply le_trans (pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hsize)
    norm_num
  have he : Real.exp (14*Real.log 2) = (2:ℝ)^14 := by
    have h := Real.exp_natCast_mul 14 (Real.log 2)
    rw [Real.exp_log (by norm_num : (0:ℝ)<2)] at h
    norm_num at h ⊢
    exact h
  rw [he]
  apply lt_of_le_of_lt _ ha.price
  apply add_le_add le_rfl
  rw [allowance,mul_comm 8 tiny]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by norm_num [tiny])) (by positivity)

end Page
