module

public import AffineCoverDefs

@[expose] public section

/-! Compactness and simultaneous row bounds for the two terminal case partitions. -/

open Finset Real

namespace Page

/-- Only lower thresholds enter the row estimates. Cover by open sets imposing
those thresholds with half the radius reserved for the error in a row. -/
private theorem cover_finite {K : Set Rates} (hK : IsCompact K)
    (r : K → ℝ) (hr : ∀ p, 0 < r p) :
    ∃ s : Finset K, ∃ ρ : ℝ, 0 < ρ ∧ ∀ x : Rates,
      (∃ q ∈ K, ∀ c, |x c - q c| < ρ) →
      ∃ p ∈ s, ∀ c, p.val c - r p ≤ x c := by
  let U (p : K) := {q : Rates | ∀ c, p.val c - r p / 2 < q c}
  have hOpen (p : K) : IsOpen (U p) := by
    unfold U
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun c => isOpen_lt continuous_const (continuous_apply c)
  have hCover : K ⊆ ⋃ p, U p := by
    intro q hq
    let p : K := ⟨q, hq⟩
    exact Set.mem_iUnion.mpr ⟨p, fun _ => sub_lt_self _ (half_pos (hr p))⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hOpen hCover
  have hRadius : ∃ ρ : ℝ, 0 < ρ ∧ ∀ p ∈ s, ρ ≤ r p / 2 := by
    by_cases h : s.Nonempty
    · obtain ⟨p, _, hp⟩ := s.exists_min_image (fun p => r p / 2) h
      exact ⟨r p / 2, half_pos (hr p), hp⟩
    · exact ⟨1, zero_lt_one, fun p hp => (h ⟨p, hp⟩).elim⟩
  obtain ⟨ρ, hρ, hsmall⟩ := hRadius
  refine ⟨s, ρ, hρ, ?_⟩
  rintro x ⟨q, hq, hx⟩
  obtain ⟨p, hp, hbox⟩ := Set.mem_iUnion₂.mp (hs hq)
  refine ⟨p, hp, fun c => ?_⟩
  linarith only [hbox c, hsmall p hp, (abs_lt.mp (hx c)).1]

/-- Sum the local cardinality bounds over a fixed finite subcover. The
resulting logarithmic offset is independent of the finite row space. -/
theorem cover : CoverClaim := by
  classical
  intro K hK R hR
  obtain ⟨r, hr⟩ := Classical.axiomOfChoice fun p : K => hR p p.property
  obtain ⟨E, hE⟩ := Classical.axiomOfChoice fun p : K => (hr p).2
  obtain ⟨s, ρ, hρ, hs⟩ := cover_finite hK r fun p => (hr p).1
  refine ⟨ρ, hρ, log (∑ p ∈ s, exp (E p)), ?_⟩
  intro V _ _ Y f M hY hnear hlocal
  let X (p : K) := Y.filter fun v => ∀ c, p.val c - r p ≤ f v c
  have hsub : Y ⊆ s.biUnion X := by
    intro v hv
    obtain ⟨p, hp, hrow⟩ := hs (f v) (hnear v hv)
    exact mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨hv, hrow⟩⟩
  have hbound (p : K) : ((X p).card : ℝ) ≤ exp M * exp (E p) := by
    rw [← exp_add]
    by_cases hX : (X p).Nonempty
    · have hpos : 0 < ((X p).card : ℝ) := by exact_mod_cast card_pos.mpr hX
      apply (log_le_iff_le_exp hpos).mp
      exact hlocal p p.property (r p) (E p) (hE p) (X p) (filter_subset _ _) hX
        fun _ hv => (mem_filter.mp hv).2
    · rw [not_nonempty_iff_eq_empty.mp hX, card_empty, Nat.cast_zero]
      exact (exp_pos _).le
  have hpos : 0 < (Y.card : ℝ) := by exact_mod_cast card_pos.mpr hY
  apply (log_le_iff_le_exp hpos).mpr
  calc
    (Y.card : ℝ) ≤ ∑ p ∈ s, ((X p).card : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ p ∈ s, exp M * exp (E p) := sum_le_sum fun p _ => hbound p
    _ = exp M * ∑ p ∈ s, exp (E p) := (mul_sum _ _ _).symm
    _ ≤ exp (M + log (∑ p ∈ s, exp (E p))) := by
      rw [exp_add]
      exact mul_le_mul_of_nonneg_left (le_exp_log _) (exp_pos _).le

end Page
