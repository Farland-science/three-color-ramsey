module

public import PageShifts

@[expose] public section

/-! A common set of good rows from the normalization and the shift
variation. All sums retain the original weights on that set. -/
open Finset Real Profile Filter
noncomputable section
namespace Page
open scoped Classical

theorem pin_nonnegative (b : Prop) : 0 ≤ pin b := by unfold pin; split <;> norm_num

namespace World
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    (P : World I V)

def r₀ (j : I) := 1 + (P.p j + P.δ j)/P.δ j
def ratio (i : V) (j : I) := (P.degree i j/P.gap i j)/P.r₀ j
def error (i : V) (j : I) := dot (P.q i j) (tweak (P.ν j) (P.h j)) - 1

def Good (i : V) : Prop :=
  0 < P.μ.w i ∧ ∀ j, P.n*|P.error i j| ≤ P.τ ∧ |P.u j i-1| ≤ P.τ

def F := univ.filter P.Good

theorem memF {i : V} : i ∈ P.F ↔ P.Good i := by simp [F]

theorem r₀pos (j : I) : 0 < P.r₀ j :=
  add_pos zero_lt_one (div_pos (add_pos (P.cert.toRoom.Ppos j) (P.cert.sh j).1) (P.cert.sh j).1)

theorem ratio_close {i : V} (hi : P.Good i) (j : I) :
    |P.ratio i j - 1| ≤ P.τ := by
  let a := (P.p j + P.δ j)/P.δ j
  have ha : 0 < a := div_pos (add_pos (P.cert.toRoom.Ppos j) (P.cert.sh j).1) (P.cert.sh j).1
  have hu : P.degree i j / P.gap i j = 1 + P.u j i * a := by
    have h1 := (P.gap_pos hi.1 j).ne'
    have h2 := (P.cert.sh j).1.ne'
    unfold u a
    field_simp
    unfold gap
    ring
  have hratio : P.ratio i j - 1 = (P.u j i - 1) * (a/P.r₀ j) := by
    rw [ratio,hu]
    have hz := (P.r₀pos j).ne'
    field_simp
    unfold a r₀
    ring
  have hf : a/P.r₀ j ≤ 1 := (div_le_one (P.r₀pos j)).mpr (le_add_of_nonneg_left zero_le_one)
  rw [hratio,abs_mul,abs_of_pos (div_pos ha (P.r₀pos j))]
  exact (mul_le_of_le_one_right (abs_nonneg _) hf).trans (hi.2 j).2

theorem error_eq {i : V} (hi : 0 < P.μ.w i) (j : I) :
    P.raw i j - P.degree i j = P.gap i j * P.error i j := by
  let ν := P.ν j
  let b := P.h j
  have hp : ∀ y, (ν.w y)^b * (ν.w y)^(1-b) = ν.w y := by
    intro y
    rw [← Real.rpow_add_of_nonneg (ν.nonneg _) (P.cert.hpos j).le
      (sub_nonneg.mpr (P.cert.hle j)),add_sub_cancel,Real.rpow_one]
  have hgap := (P.gap_pos hi j).ne'
  have hn := (norm_pos ν b).ne'
  have heu : P.gap i j * dot (P.q i j) (tweak ν b) =
      ν.E (fun y => P.bits j i y - P.p j - P.δ j) := by
    rw [dot,mul_sum,Law.E]
    apply sum_congr rfl
    intro y _
    change P.gap i j * ((ν.w y^b * P.M j i y / P.E i j) *
      (norm ν b * ν.w y^(1-b))) = ν.w y * P.M j i y
    rw [P.E_eq]
    change P.gap i j * ((ν.w y ^ b * P.M j i y / (norm ν b * P.gap i j)) *
      (norm ν b * ν.w y ^ (1-b))) = _
    field_simp
    linarith only [congrArg (fun z => z * P.M j i y) (hp y)]
  rw [Law.sub,Law.sub,Law.const,Law.const] at heu
  rw [error,mul_sub]
  change _ = P.gap i j * dot (P.q i j) (tweak ν b) - _
  rw [heu,mul_one]
  change P.raw i j - P.degree i j = P.raw i j - P.p j - P.δ j - P.gap i j
  unfold gap
  ring

theorem degree_close {i : V} (hi : P.Good i) (j : I) :
    P.n * |P.raw i j - P.degree i j| ≤ P.τ := by
  rw [P.error_eq hi.1,abs_mul,abs_of_pos (P.gap_pos hi.1 j)]
  have hu : P.gap i j ≤ 1 := by
    unfold gap
    have hp : 0 < P.p j := P.cert.toRoom.Ppos j
    linarith only [P.degree_le i j, hp, (P.cert.sh j).1]
  exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) hu)
    (Nat.cast_nonneg P.n)).trans (hi.2 j).1

private def penalty (i : V) (j : I) :=
  pin (P.τ < P.n*|P.error i j|) + pin (P.τ < |P.u j i-1|)

private theorem penalty_nn (i : V) (j : I) : 0 ≤ P.penalty i j :=
  add_nonneg (pin_nonnegative _) (pin_nonnegative _)

private theorem penalty_sum (transfer : TransferClaim) (j : I) :
    P.μ.E (fun i => P.penalty i j) ≤ P.d/3 := by
  have hu := P.cert.deviation j P.μ (P.ν j) (P.Y j) (fun i => P.q i j)
    (P.cert.supp j).nonempty (P.cert.supp j) (P.stationary transfer j)
  have hv := P.u_concentrated j
  unfold penalty
  rw [Law.add]
  exact (add_le_add hu hv).trans_eq (by ring)

private theorem penalty_bad {i : V} (hi : 0 < P.μ.w i) (he : ¬ P.Good i) :
    1 ≤ ∑ j, P.penalty i j := by
  have hh : ¬ ∀ j, P.n*|P.error i j| ≤ P.τ ∧ |P.u j i-1| ≤ P.τ :=
    fun hh => he ⟨hi, hh⟩
  obtain ⟨j,hj⟩ := not_forall.mp hh
  apply le_trans _ (single_le_sum (f:=P.penalty i) (fun k _ => P.penalty_nn i k) (mem_univ j))
  rw [penalty]
  by_cases hl : P.n*|P.error i j| ≤ P.τ
  · have hd : P.τ < |P.u j i-1| := lt_of_not_ge (fun h => hj ⟨hl,h⟩)
    rw [show pin (P.τ < |P.u j i-1|) = 1 from ite_eq_left hd]
    exact le_add_of_nonneg_left (pin_nonnegative _)
  · rw [show pin (P.τ < P.n*|P.error i j|) = 1 from ite_eq_left (lt_of_not_ge hl)]
    exact le_add_of_nonneg_right (pin_nonnegative _)

theorem regular (transfer : TransferClaim) :
    1 - P.d ≤ ∑ i ∈ P.F, P.μ.w i := by
  have hu : P.μ.E (fun i => ∑ j, P.penalty i j) ≤ P.d := by
    rw [Law.E]
    simp only [mul_sum]
    rw [sum_comm]
    apply (sum_le_sum (s:=univ) (fun j _ => P.penalty_sum transfer j)).trans
    rw [sum_const,nsmul_eq_mul,card_univ]
    have hs : (Fintype.card I:ℝ) ≤ 3 := by exact_mod_cast (card_le P.cert.approved)
    nlinarith only [mul_le_mul_of_nonneg_right hs P.cert.pos.le]
  have h1 : 1 ≤ (∑ i ∈ P.F, P.μ.w i) + P.μ.E (fun i => ∑ j, P.penalty i j) := by
    rw [← P.μ.total,F,sum_filter,Law.E,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    by_cases hi : P.Good i
    · rw [ite_eq_left hi]
      exact le_add_of_nonneg_right (mul_nonneg (P.μ.nonneg i)
        (sum_nonneg (fun j _ => P.penalty_nn i j)))
    rw [ite_eq_right hi,zero_add]
    rcases (P.μ.nonneg i).eq_or_lt with hz|hl
    · simp only [← hz,zero_mul,le_refl]
    · exact le_mul_of_one_le_right hl.le (P.penalty_bad hl hi)
  linarith only [hu,h1]

end World
end Page
