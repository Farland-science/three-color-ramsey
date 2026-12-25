module

public import PageStationary

@[expose] public section

/-! Changing the shift in just one column controls the pressure ratio on
all but a small amount of row mass. -/
open Finset Real Profile Filter
noncomputable section
namespace Page
open scoped Classical

private theorem prod_at {I : Type} [Fintype I] [DecidableEq I]
    (j : I) (f g : I → ℝ) (r : ℝ) (h : f j = g j * r)
    (equal : ∀ k, k ≠ j → f k = g k) : (∏ k, f k) = (∏ k, g k)*r := by
  have he : ∏ k ∈ univ.erase j, f k = ∏ k ∈ univ.erase j, g k :=
    prod_congr rfl fun k hk => equal k (mem_erase.mp hk).1
  rw [← prod_erase_mul _ f (mem_univ j),← prod_erase_mul _ g (mem_univ j),he,h,mul_assoc]

namespace World
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    (P : World I V)

def u (j : I) (i : V) := P.δ j / P.gap i j

def shifted (j : I) (l : ℝ) := Function.update P.δ j (l*P.δ j)

private theorem shifted_prod (j : I) (l : ℝ) :
    ∏ k, P.shifted j l k = (∏ k, P.δ k)*l := by
  apply prod_at j _ _ l
  · rw [shifted,Function.update_self,mul_comm]
  · intro k hk
    rw [shifted, Function.update_of_ne hk]

private theorem shifted_entry (j : I) (l : ℝ) {i : V} (hi : 0 < P.μ.w i) :
    entry (kernel P.base (P.shifted j l)) P.ν P.h i j =
      P.E i j * (1+(1-l)*P.u j i) := by
  have hx : entry (kernel P.base (P.shifted j l)) P.ν P.h i j =
      norm (P.ν j) (P.h j) * (P.degree i j - P.p j - l * P.δ j) := by
    rw [entry,rpow_average]
    change _ * (P.ξ j).E (fun y => P.bits j i y-P.p j-P.shifted j l j) = _
    rw [Law.sub,Law.sub,Law.const,Law.const,shifted,Function.update_self]
    rfl
  rw [hx,P.E_eq,u]
  have hgap := (P.gap_pos hi j).ne'
  rw [show P.degree i j - P.p j - l * P.δ j = P.gap i j + (1-l)*P.δ j by
    unfold gap; ring]
  field_simp

private theorem shifted_row (j : I) (l : ℝ) {i : V} (hi : 0 < P.μ.w i) :
    row P.n (kernel P.base (P.shifted j l)) P.ν P.h i =
      P.R i * (max 0 (1+(1-l)*P.u j i))^P.n := by
  apply prod_at j _ _ _
  · rw [P.shifted_entry j l hi]
    change _ = (max 0 (P.E i j))^P.n * _
    rw [max_eq_right (P.live_entry hi j).le,← mul_pow,
      mul_max_of_nonneg _ _ (P.live_entry hi j).le,mul_zero]
  · intro k hk
    have hm : kernel P.base (P.shifted j l) k = P.M k := by
      funext x y
      rw [kernel,shifted,Function.update_of_ne hk]
      rfl
    simp only [entry,hm]

theorem shift_control (j : I) (l : ℝ) (hl : 19/20 ≤ l) (hu : l ≤ 21/20) :
    P.μ.E (fun i => (l * max 0 (1+(1-l)*P.u j i))^P.n) ≤ 1 := by
  have hp : 0 ≤ l := by linarith only [hl]
  have hnew : Admissible P.Y P.ν (P.shifted j l) := by
    refine ⟨P.cert.supp,fun k => ?_⟩
    by_cases he : k = j
    · subst k
      rw [shifted,Function.update_self]
      exact ⟨mul_nonneg hp (P.cert.sh j).1.le,by
        nlinarith only [mul_le_mul_of_nonneg_right hu (P.cert.sh j).1.le,P.shift_small j]⟩
    · rw [shifted,Function.update_of_ne he]
      exact ⟨(P.cert.sh k).1.le,(P.cert.sh k).2⟩
  have hz := P.cert.peak P.ν (P.shifted j l) hnew
  rw [merit,merit,P.shifted_prod,mul_pow,mul_assoc] at hz
  have hh := le_of_mul_le_mul_left hz (pow_pos (prod_pos (fun k _ => (P.cert.sh k).1)) P.n)
  apply le_of_mul_le_mul_left _ P.Spos
  rw [mul_one]
  apply le_trans _ hh
  rw [P.over_rows,rows,mul_sum,mul_sum]
  apply sum_le_sum
  intro i hi
  rcases (P.μ.nonneg i).eq_or_lt with hzero|hpos
  · rw [← hzero,zero_mul,mul_zero]
    exact mul_nonneg (pow_nonneg hp _) (row_nn _ _ _ _ _)
  rw [P.shifted_row j l hpos,P.distrib i,ite_eq_left hi,← mul_assoc P.S,
    mul_div_cancel₀ _ P.Spos.ne',mul_pow]
  exact le_of_eq (mul_left_comm _ _ _)

theorem u_concentrated (j : I) :
    P.μ.E (fun i => pin (P.τ < |P.u j i - 1|)) ≤ P.d/6 :=
  P.cert.shift P.μ (P.u j) (P.shift_control j)

end World
end Page
