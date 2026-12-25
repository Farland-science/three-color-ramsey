module

public import AffineStatement
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Moving from a strict logarithmic threshold to the integer Ramsey
number costs only an absolute additive constant, for all three orders. -/
open Finset Real
noncomputable section
namespace Page.Affine

theorem equal_orders (k : ℕ) : Rabc k k k = R₃ k := by
  have h : ![k,k,k] = (fun _ : Fin 3 => k) := by
    funext i
    fin_cases i <;> rfl
  simp only [Rabc, R₃, TripleAt, RamseyAt, h]

theorem three_orders_from (h : AffineClaim) : TripleOrderClaim := by
  obtain ⟨C,hC⟩ := h
  let B := max C 0
  have hp : 0 ≤ B := le_max_right _ _
  have hwin (a b c : ℕ) : TripleAt a b c (Rabc a b c) ∧
      (Rabc a b c:ℝ) ≤ Real.exp (0.97706 * ((a:ℝ)+b+c)+(B+Real.log 3)) := by
    let price := (0.97706:ℝ) * ((a:ℝ)+b+c)
    have hprice : 0 ≤ price := by unfold price; positivity
    let x := Real.exp (price+B)
    let N := ⌈x⌉₊+1
    have hn : 0 < N := Nat.succ_pos _
    have hx : 1 ≤ x := Real.one_le_exp (add_nonneg hprice hp)
    have hhi : x < (N:ℝ) := by
      unfold N
      rw [Nat.cast_add,Nat.cast_one]
      exact (Nat.le_ceil x).trans_lt (lt_add_one _)
    have hw : TripleAt a b c N := hC ![a,b,c] N hn (by
      rw [Fin.sum_univ_three]
      change price+C < Real.log N
      apply (Real.lt_log_iff_exp_lt (Nat.cast_pos.mpr hn)).mpr
      exact (Real.exp_le_exp.mpr (add_le_add le_rfl (le_max_left C 0))).trans_lt hhi)
    have hm : N ∈ {N : ℕ | TripleAt a b c N} := hw
    refine ⟨Nat.sInf_mem ⟨N,hm⟩,?_⟩
    have hl : (Rabc a b c:ℝ) ≤ (N:ℝ) := by exact_mod_cast (Nat.sInf_le hm)
    rw [← add_assoc,Real.exp_add _ (Real.log 3),Real.exp_log (by norm_num : (0:ℝ)<3)]
    apply hl.trans
    change ((⌈x⌉₊+1:ℕ):ℝ) ≤ x*3
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [hx,Nat.ceil_lt_add_one (zero_le_one.trans hx)]
  refine ⟨fun a b c => (hwin a b c).1, B+Real.log 3, ?_⟩
  intro a b c ha hb hc
  obtain ⟨i,S,hs,_⟩ := (hwin a b c).1 (fun _ _ => 0) (fun _ _ => rfl)
  have hcard : 0 < S.card := by
    rw [hs]
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  have hpos : 0 < Rabc a b c := by
    simpa only [Fintype.card_fin] using hcard.trans_le (card_le_univ S)
  exact ⟨hpos,(Real.log_le_iff_le_exp (Nat.cast_pos.mpr hpos)).mpr (hwin a b c).2⟩

end Page.Affine
