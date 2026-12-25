module

public import PageExtremal

@[expose] public section

/-! Normalize a hypothetical extremal configuration. Only positive-mass
rows are used when dividing by an entry. -/
open Finset Real Profile Filter
noncomputable section
namespace Page
open scoped Classical

structure World (I V : Type) [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] where
  T : Config I
  χ : V → V → Col
  d : ℝ
  τ : ℝ
  n : ℕ
  X : Finset V
  Y : I → Finset V
  ν : I → Law V
  δ : I → ℝ
  cert : Extremal T χ d τ n X Y ν δ

theorem law_live {V : Type} [Fintype V] (μ : Law V) : ∃ i, 0 < μ.w i := by
  by_contra! hno
  have hz := sum_nonpos (s:=univ) fun i _ => hno i
  rw [μ.total] at hz
  exact one_pos.not_ge hz

theorem norm_pos {V : Type} [Fintype V] (ν : Law V) (h : ℝ) : 0 < norm ν h := by
  obtain ⟨i,hi⟩ := law_live ν
  exact (Real.rpow_pos_of_pos hi h).trans_le
    (single_le_sum (f:=fun j => (ν.w j)^h) (fun j _ => Real.rpow_nonneg (ν.nonneg j) _) (mem_univ i))

theorem bit_nn {V : Type} (χ : V → V → Col) (c : Col) (v w : V) : 0 ≤ bit χ c v w := by
  unfold bit
  split <;> norm_num

theorem bit_le {V : Type} (χ : V → V → Col) (c : Col) (v w : V) : bit χ c v w ≤ 1 := by
  unfold bit
  split <;> norm_num

theorem rpow_average {V : Type} [Fintype V] (ν : Law V) (h : ℝ)
    (f : V → ℝ) :
    ∑ i, (ν.w i)^h*f i = norm ν h * (∑ i, ((ν.w i)^h/norm ν h) * f i) := by
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← mul_assoc,mul_div_cancel₀ _ (norm_pos _ _).ne']

namespace World
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  (P : World I V)

abbrev M := matrix P.T P.χ P.d P.δ
abbrev h := power P.T P.d P.n
abbrev p := shiftedP P.T P.d
abbrev J := shiftedT P.T P.d
abbrev base := seed P.T P.χ P.d
abbrev bits (j : I) := bit P.χ (P.T.col j)
abbrev E (i : V) (j : I) := entry P.M P.ν P.h i j
abbrev S := rows P.n P.M P.ν P.h P.X
abbrev R (i : V) := row P.n P.M P.ν P.h i
abbrev q (i : V) (j : I) := quotient P.M P.ν P.h i j

theorem Spos : 0 < P.S := P.cert.rpos

def μ : Law V where
  w i := if i ∈ P.X then P.R i/P.S else 0
  nonneg i := by split; exact div_nonneg (row_nn _ _ _ _ _) P.Spos.le; exact le_rfl
  total := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
    simp only [div_eq_mul_inv,← sum_mul]
    exact mul_inv_cancel₀ P.Spos.ne'

theorem distrib : Distribution P.n P.M P.ν P.h P.X P.μ := by
  intro i
  by_cases hi : i ∈ P.X <;> simp only [μ,hi,ite_true,ite_false]

theorem live_mem {i : V} (hi : 0 < P.μ.w i) : i ∈ P.X := by
  by_contra hx
  rw [P.distrib i, ite_eq_right hx] at hi
  exact lt_irrefl _ hi

theorem live_entry {i : V} (hi : 0 < P.μ.w i) (j : I) : 0 < P.E i j := by
  have hx := P.live_mem hi
  rw [P.distrib i, ite_eq_left hx] at hi
  by_contra! hno
  have hz : row P.n P.M P.ν P.h i = 0 :=
    prod_eq_zero (mem_univ j) (by
      rw [max_eq_left hno,zero_pow P.cert.npos.ne'])
  rw [hz,zero_div] at hi
  exact lt_irrefl _ hi

theorem q_total {i : V} (hi : 0 < P.μ.w i) (j : I) : ∑ y, P.q i j y = 1 := by
  simp only [q,quotient,div_eq_mul_inv,← sum_mul]
  exact mul_inv_cancel₀ (P.live_entry hi j).ne'

def ξ (j : I) : Law V where
  w y := (P.ν j).w y ^ P.h j / norm (P.ν j) (P.h j)
  nonneg y := div_nonneg (Real.rpow_nonneg ((P.ν j).nonneg y) _) (norm_pos _ _).le
  total := by
    simp only [div_eq_mul_inv,← sum_mul]
    exact mul_inv_cancel₀ (norm_pos _ _).ne'

def degree (i : V) (j : I) := (P.ξ j).E (P.bits j i)
def raw (i : V) (j : I) := (P.ν j).E (P.bits j i)
def gap (i : V) (j : I) := P.degree i j - P.p j - P.δ j

theorem degree_le (i : V) (j : I) : P.degree i j ≤ 1 :=
  ((P.ξ j).mono (g:=fun _ => 1) (fun _ => bit_le _ _ _ _)).trans_eq ((P.ξ j).const _)

theorem raw_bounds (i : V) (j : I) : 0 ≤ P.raw i j ∧ P.raw i j ≤ 1 :=
  ⟨(P.ν j).ge_zero (fun _ => bit_nn _ _ _ _),
    ((P.ν j).mono (g:=fun _ => 1) (fun _ => bit_le _ _ _ _)).trans_eq ((P.ν j).const _)⟩

theorem E_eq (i : V) (j : I) :
    P.E i j = norm (P.ν j) (P.h j) * P.gap i j := by
  rw [E,entry,rpow_average]
  change _ * (P.ξ j).E (fun y => P.bits j i y-P.p j-P.δ j) = _
  rw [Law.sub,Law.sub,Law.const,Law.const]
  rfl

theorem gap_pos {i : V} (hi : 0 < P.μ.w i) (j : I) : 0 < P.gap i j := by
  by_contra! hno
  have hu := P.live_entry hi j
  rw [P.E_eq] at hu
  exact hu.not_ge (mul_nonpos_of_nonneg_of_nonpos (norm_pos _ _).le hno)

theorem degree_gt {i : V} (hi : 0 < P.μ.w i) (j : I) : P.p j < P.degree i j := by
  have hg := P.gap_pos hi j
  unfold gap at hg
  linarith only [hg,(P.cert.sh j).1]

theorem degree_pos {i : V} (hi : 0 < P.μ.w i) (j : I) : 0 < P.degree i j :=
  (P.cert.toRoom.Ppos j).trans (P.degree_gt hi j)

theorem shift_small (j : I) : P.δ j < 19/20 := by
  obtain ⟨i,hi⟩ := law_live P.μ
  have hg := P.gap_pos hi j
  unfold gap at hg
  have hp : 1/20 < P.p j := P.cert.min j
  linarith only [hg,hp,P.degree_le i j]

end World
end Page
