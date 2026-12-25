module

public import AffineStatement
public import AffineGrid

@[expose] public section

/-! The plane for the constant row applies to unequal orders. Equal
target orders then give the exponential estimate for the least winner. -/
open Finset Real Filter
noncomputable section
namespace Page.Affine
open scoped Classical

theorem unequal_of_plane {u : Rates} (hu : ∀ c, u c = 0.97706)
    (bound : Plane u) : AffineClaim := by
  obtain ⟨B,hB⟩ := bound
  refine ⟨B,?_⟩
  intro k N hN hlarge χ hs
  by_contra bad
  have hav : Avoids χ k univ := by
    intro c S _ hmono
    by_contra! hle
    obtain ⟨Z,hZ,hcard⟩ := exists_subset_card_eq hle
    exact bad ⟨c,Z,hcard,fun i hi j hj hne => hmono i (hZ hi) j (hZ hj) hne⟩
  have hsz := hB (Fin N) χ univ k hs (card_pos.mp (by simpa using hN)) hav
  rw [size, card_univ, Fintype.card_fin, charge, funext hu, ← mul_sum] at hsz
  exact hlarge.not_ge hsz

theorem diagonal_rate (general : AffineClaim) : RateClaim := by
  obtain ⟨C,hC⟩ := general
  refine ⟨C,fun k N hN hlarge => hC (fun _ => k) N hN ?_⟩
  rw [Fin.sum_univ_three]
  linarith only [hlarge]

def rate : ℝ := 2.93118

theorem exp_bound : Real.exp rate < 18.749742144 := by
  have h := Checked.exp_upper (z:=293118000000000000000)
    (x:=Checked.scalar 1874974214400000000000) (by decide +kernel)
  norm_num [Checked.scalar_val] at h
  norm_num [rate]
  exact h

private theorem ramsey_uniform (graph_rate : RateClaim) :
    (∀ k, RamseyAt k (R₃ k)) ∧
      ∃ C : ℝ, ∀ k : ℕ, (R₃ k:ℝ) ≤ Real.exp (rate*k+C) := by
  obtain ⟨C,hC⟩ := graph_rate
  let B := max C 0
  have hp : 0 ≤ B := le_max_right _ _
  have hf : 0 ≤ rate := by norm_num [rate]
  have h (k : ℕ) : RamseyAt k (R₃ k) ∧
      (R₃ k:ℝ) ≤ Real.exp (rate*k+(B+Real.log 3)) := by
    let x := Real.exp (rate*k+B)
    let N := ⌈x⌉₊+1
    have hn : 0 < N := by unfold N; omega
    have hx : 1 ≤ x := Real.one_le_exp (add_nonneg (mul_nonneg hf (Nat.cast_nonneg _)) hp)
    have hhi : x < (N:ℝ) := by
      unfold N
      rw [Nat.cast_add,Nat.cast_one]
      exact (Nat.le_ceil x).trans_lt (lt_add_one _)
    have hw : RamseyAt k N := hC k N hn (by
      apply (Real.lt_log_iff_exp_lt (Nat.cast_pos.mpr hn)).mpr
      exact (Real.exp_le_exp.mpr (add_le_add le_rfl (le_max_left C 0))).trans_lt hhi)
    have hm : N ∈ {N : ℕ | RamseyAt k N} := hw
    refine ⟨Nat.sInf_mem ⟨N,hm⟩,?_⟩
    have hl : (R₃ k:ℝ) ≤ (N:ℝ) := by exact_mod_cast (Nat.sInf_le hm)
    rw [← add_assoc,Real.exp_add _ (Real.log 3),Real.exp_log (by norm_num : (0:ℝ)<3)]
    apply hl.trans
    change ((⌈x⌉₊+1:ℕ):ℝ) ≤ x*3
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [hx,Nat.ceil_lt_add_one (zero_le_one.trans hx)]
  exact ⟨fun k => (h k).1, B+Real.log 3,fun k => (h k).2⟩

theorem log_from (hr : RateClaim) : OrderClaim := by
  obtain ⟨hwin,C,hC⟩ := ramsey_uniform hr
  refine ⟨C,?_⟩
  intro k hk
  obtain ⟨_,S,hs,_⟩ := hwin k (fun _ _ => 0) (fun _ _ => rfl)
  have hle : k ≤ R₃ k := by
    simpa only [hs,Fintype.card_fin] using card_le_univ S
  have hpos : (0:ℝ) < R₃ k := Nat.cast_pos.mpr (lt_of_lt_of_le hk hle)
  exact ⟨hle,(Real.log_le_iff_le_exp hpos).mpr (hC k)⟩

theorem eventually_below (hr : RateClaim) {b : ℝ} (hb : Real.exp rate < b) :
    ∀ᶠ k : ℕ in atTop, (R₃ k:ℝ) < b^k := by
  obtain ⟨C,hC⟩ := (ramsey_uniform hr).2
  have hp := (Real.exp_pos _).trans hb
  have hlog : 0 < Real.log b - rate := sub_pos.mpr ((Real.lt_log_iff_exp_lt hp).mpr hb)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop
    (C/(Real.log b-rate)))] with k hk
  change C/(Real.log b-rate) < (k:ℝ) at hk
  apply (hC k).trans_lt
  have h₁ : rate*k+C < (k:ℝ)*Real.log b := by linarith only [(div_lt_iff₀ hlog).mp hk]
  simpa only [Real.exp_natCast_mul,Real.exp_log hp] using Real.exp_lt_exp.mpr h₁

theorem ramsey_from (hr : RateClaim) : RamseyClaim := by
  refine ⟨(ramsey_uniform hr).1,?_⟩
  exact (eventually_below hr exp_bound).and
    (eventually_below hr (exp_bound.trans (by norm_num : (18.749742144:ℝ)<18.75)))

theorem root_from (hr : RateClaim) : RootClaim := by
  refine ⟨?_,exp_bound,by norm_num⟩
  apply le_of_forall_pos_le_add
  intro ε hε
  let b := Real.exp rate+ε
  have hb : Real.exp rate < b := lt_add_of_pos_right _ hε
  have hnonneg (i : ℕ) : 0 ≤ (R₃ i:ℝ)^((i:ℝ)⁻¹) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  apply limsup_le_of_le (isCoboundedUnder_le_of_le atTop hnonneg)
  filter_upwards [eventually_below hr hb,eventually_gt_atTop 0] with k hk hk₀
  apply (Real.rpow_le_rpow (Nat.cast_nonneg _) hk.le
    (inv_nonneg.mpr (Nat.cast_nonneg k))).trans
  exact (Real.pow_rpow_inv_natCast ((Real.exp_pos _).trans hb).le hk₀.ne').le

end Page.Affine
