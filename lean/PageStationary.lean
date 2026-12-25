module

public import PageWorld

@[expose] public section

/-! Normalize an arbitrary nonnegative tilt in one column. Restricting
that column to a subset earns the power of the column cardinality ratio. -/
open Finset Real Profile Filter
noncomputable section
namespace Page
open scoped Classical

def mark {V : Type} [DecidableEq V] (S : Finset V) (i : V) := if i ∈ S then (1:ℝ) else 0

theorem mark_nn {V : Type} [DecidableEq V] (S : Finset V) (i : V) : 0 ≤ mark S i := by
  unfold mark
  split <;> norm_num

def single {I V : Type} [DecidableEq I] (j : I) (f : V → ℝ) (k : I) (y : V) :=
  if k = j then f y else 1

theorem single_nn {I V : Type} [DecidableEq I] (j : I) {f : V → ℝ} (hf : ∀ y, 0 ≤ f y)
    (k : I) (y : V) : 0 ≤ single j f k y := by
  unfold single
  split
  · exact hf _
  · exact zero_le_one

namespace World
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    (P : World I V)

abbrev respon (f : I → V → ℝ) (i : V) := response P.n P.M P.ν P.h f i
abbrev pay (f : I → V → ℝ) := costProduct P.n P.ν P.h f

theorem response_nn (f : I → V → ℝ) (i : V) : 0 ≤ P.respon f i :=
  prod_nonneg fun _ _ => pow_nonneg (le_max_left _ _) _

theorem peak_rows (ν' : I → Law V) (hs : ∀ l, Supported (ν' l) (P.Y l)) :
    rows P.n P.M ν' P.h P.X ≤ 1 * P.S := by
  have hu := P.cert.peak ν' P.δ ⟨hs,fun l => ⟨(P.cert.sh l).1.le,(P.cert.sh l).2⟩⟩
  rw [one_mul]
  exact le_of_mul_le_mul_left hu (pow_pos (prod_pos (fun j _ => (P.cert.sh j).1)) _)

theorem over_rows (f : V → ℝ) : P.μ.E f = ∑ i ∈ P.X, P.μ.w i * f i := by
  apply (sum_subset (subset_univ P.X) ?_).symm
  intro i _ hi
  rw [P.distrib i,ite_eq_right hi,zero_mul]

theorem transfer_all (transfer : TransferClaim) (f : I → V → ℝ)
    (hf : ∀ j y, 0 ≤ f j y) :
    P.μ.E (P.respon f) ≤ P.pay f := by
  have h := transfer P.n P.M P.h P.X P.X P.Y P.μ P.ν f 1
    P.cert.npos P.cert.hpos P.Spos P.distrib hf
    (fun j y hy => Or.inl (P.cert.supp j y hy)) P.peak_rows
  rw [one_mul] at h
  rw [P.over_rows]
  exact h

theorem response_single (j : I) (f : V → ℝ) :
    P.μ.E (fun i => (max 0 (dot (P.q i j) f))^P.n) = P.μ.E (P.respon (single j f)) := by
  apply sum_congr rfl
  intro i _
  rcases (P.μ.nonneg i).eq_or_lt with hi|hi
  · rw [← hi,zero_mul,zero_mul]
  apply congrArg (fun z => P.μ.w i * z)
  rw [respon,response,prod_eq_single j]
  · rw [show single j f j = f by funext y; exact ite_eq_left rfl]
  · intro k _ hk
    have hu : dot (quotient P.M P.ν P.h i k) (single j f k) = 1 := by
      simp only [dot,single,ite_eq_right hk,mul_one]
      exact P.q_total hi k
    rw [hu,max_eq_right zero_le_one,one_pow]
  · simp

theorem pay_single (j : I) (f : V → ℝ) :
    P.pay (single j f) = tariff (P.ν j) (P.h j) P.n f := by
  rw [pay,costProduct,prod_eq_single j]
  · rw [show single j f j = f by funext y; exact ite_eq_left rfl]
  · intro k _ hk
    simp only [tariff,single,ite_eq_right hk,Real.one_rpow,Law.const]
  · simp

theorem mark_cost (j : I) (S : Finset V) :
    P.pay (single j (mark S)) = (mass (P.ν j) S)^(P.h j*P.n) := by
  rw [P.pay_single,tariff]
  congr 1
  have hpos : 1 / P.h j ≠ 0 := (one_div_pos.mpr (P.cert.hpos j)).ne'
  simp only [Law.E,mark,ite_pow,Real.one_rpow,Real.zero_rpow hpos,mul_ite,mul_one,mul_zero,
    ← sum_filter,filter_mem_eq_inter,univ_inter,mass]

theorem stationary (transfer : TransferClaim) (j : I) :
    Stationary P.μ (P.ν j) (P.Y j) (fun i => P.q i j) (P.h j) P.d P.n where
  one i hi := P.q_total hi j
  optimal f hf := by
    rw [P.response_single,← P.pay_single]
    exact P.transfer_all transfer _ (single_nn _ hf)
  restrict S hS hs := by
    let Y := Function.update P.Y j S
    let f := single j (mark S)
    have supp (k : I) (y : V) (hy : y ∉ Y k) : (P.ν k).w y = 0 ∨ f k y = 0 := by
      by_cases hk : k = j
      · subst k
        simp only [Y,Function.update_self] at hy
        exact Or.inr (by simp only [f,single,ite_true,mark,ite_eq_right hy])
      · simp only [Y,Function.update_of_ne hk] at hy
        exact Or.inl (P.cert.supp k y hy)
    have hu := transfer P.n P.M P.h P.X P.X Y P.μ P.ν f _ P.cert.npos P.cert.hpos
      P.Spos P.distrib (single_nn _ (mark_nn S)) supp (P.cert.restrict j S hS hs)
    have hdot (i : V) : (∑ y ∈ S, P.q i j y) = dot (P.q i j) (mark S) := by
      simp only [dot,mark,mul_ite,mul_one,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter]
    simp only [hdot]
    rw [P.response_single, ← P.mark_cost, P.over_rows]
    exact hu

end World
end Page
