module

public import PageVariational
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section

/-! Attainment of the shifted merit and the column power-sum estimate in (7). -/

open Finset Real Profile
noncomputable section
namespace Page

variable {I V : Type}

private abbrev maximumSpace (I V : Type) := (I → V → ℝ) × (I → ℝ)

private theorem maximum_weight_continuous (j : I) (y : V) :
    Continuous (fun p : maximumSpace I V => p.1 j y) :=
  (continuous_apply y).comp ((continuous_apply j).comp continuous_fst)

private theorem maximum_shift_continuous (j : I) :
    Continuous (fun p : maximumSpace I V => p.2 j) :=
  (continuous_apply j).comp continuous_snd

/-- The box includes the shifts. The equalities cut out the supported simplices. -/
private def maximumSet [Fintype V] (Y : I → Finset V) : Set (maximumSpace I V) :=
  Set.Icc 0 1 ∩
    ({p | ∀ j, ∑ y, p.1 j y = 1} ∩ {p | ∀ j y, y ∉ Y j → p.1 j y = 0})

private theorem maximum_compact [Fintype V] (Y : I → Finset V) :
    IsCompact (maximumSet Y) := by
  refine isCompact_Icc.inter_right (IsClosed.inter ?_ ?_)
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_eq
      (continuous_finsetSum _ fun y _ => maximum_weight_continuous j y) continuous_const
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_iInter fun y => isClosed_iInter fun _ =>
      isClosed_eq (maximum_weight_continuous j y) continuous_const

private theorem maximum_mem [Fintype V] {Y : I → Finset V} {ν : I → Law V} {δ : I → ℝ}
    (ha : Admissible Y ν δ) : (fun j => (ν j).w, δ) ∈ maximumSet Y := by
  refine ⟨⟨⟨fun j => (ν j).nonneg, fun j => (ha.2 j).1⟩,
    ⟨?_, fun j => (ha.2 j).2⟩⟩, fun j => (ν j).total, ha.1⟩
  intro j y
  exact (single_le_sum (fun z _ => (ν j).nonneg z) (mem_univ y)).trans_eq (ν j).total

/-- Extend merit to unrestricted real arrays. It agrees definitionally on laws. -/
private def maximumMerit [Fintype I] [Fintype V] (n : ℕ) (B : I → V → V → ℝ)
    (h : I → ℝ) (X : Finset V) (p : maximumSpace I V) : ℝ :=
  (∏ j, p.2 j)^n * ∑ i ∈ X, ∏ j, (max 0 (∑ y, (p.1 j y) ^ h j * (B j i y - p.2 j)))^n

private theorem maximum_continuous [Fintype I] [Fintype V] (n : ℕ) (B : I → V → V → ℝ)
    (h : I → ℝ) (X : Finset V) (hh : ∀ j, 0 < h j) :
    Continuous (maximumMerit n B h X) := by
  unfold maximumMerit
  refine Continuous.mul ((continuous_finsetProd _ fun j _ => maximum_shift_continuous j).pow n) ?_
  refine continuous_finsetSum _ fun i _ => continuous_finsetProd _ fun j _ => ?_
  refine (continuous_const.max (continuous_finsetSum _ fun y _ => ?_)).pow n
  exact ((Real.continuous_rpow_const (hh j).le).comp (maximum_weight_continuous j y)).mul
    (continuous_const.sub (maximum_shift_continuous j))

theorem maximum : MaxClaim := by
  intro I V _ _ _ _ n B h X Y hh hY
  have hne : (maximumSet Y).Nonempty := by
    choose a ha using hY
    let ν₀ : I → Law V := fun j =>
      ⟨fun y => if y = a j then 1 else 0, fun _ => ite_nonneg zero_le_one le_rfl, by simp⟩
    refine ⟨_, maximum_mem (ν := ν₀) (δ := 0) ⟨?_, fun _ => ⟨le_rfl, zero_le_one⟩⟩⟩
    intro j y hy
    exact ite_eq_right (show y ≠ a j from fun e => hy (e.symm ▸ ha j))
  obtain ⟨p, hp, hmax⟩ := (maximum_compact Y).exists_isMaxOn hne
    (maximum_continuous n B h X hh).continuousOn
  let ν : I → Law V := fun j => ⟨p.1 j, hp.1.1.1 j, hp.2.1 j⟩
  refine ⟨ν, p.2, ⟨hp.2.2, fun j => ⟨hp.1.1.2 j, hp.1.2.2 j⟩⟩, ?_⟩
  intro ν' δ' ha
  exact hmax (maximum_mem ha)

/-- Sum the tangent bound for the rescaled weights. Only terms in Y pay the
constant part of the tangent, even though `norm` sums over the ambient type. -/
theorem norm_bound : NormClaim := by
  intro V _ _ ν Y h hY hs hh hle
  have hcard : 0 < (Y.card : ℝ) := by exact_mod_cast card_pos.mpr hY
  have hmass : ∑ y ∈ Y, ν.w y = 1 :=
    (sum_subset (subset_univ Y) fun y _ hy => hs y hy).trans ν.total
  have hnorm : norm ν h = ∑ y ∈ Y, (ν.w y)^h := by
    symm
    exact sum_subset (subset_univ Y) fun y _ hy => by rw [hs y hy, Real.zero_rpow hh.ne']
  rw [hnorm, Real.rpow_sub hcard, Real.rpow_one, le_div_iff₀ (Real.rpow_pos_of_pos hcard h),
    mul_comm, mul_sum]
  calc
    _ ≤ ∑ y ∈ Y, (1 + h * ((Y.card : ℝ) * ν.w y - 1)) := by
      refine sum_le_sum fun y _ => ?_
      rw [← Real.mul_rpow hcard.le (ν.nonneg y)]
      have hu := mul_nonneg hcard.le (ν.nonneg y)
      simpa only [add_sub_cancel] using
        rpow_one_add_le_one_add_mul_self
          (s := (Y.card : ℝ) * ν.w y - 1) (by linarith) hh.le hle
    _ = (Y.card : ℝ) := by
      rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, ← mul_sum, hmass]
      simp

end Page
