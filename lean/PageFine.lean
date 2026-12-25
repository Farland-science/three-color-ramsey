module

public import PageRoom
public import Mathlib.Order.Filter.AtTopBot.ModEq

@[expose] public section

/-! The variational argument only needs a single even power. Select it
after the density margin and the finite collection of tilt tolerances. -/
open Finset Real Profile Filter
open scoped Topology
noncomputable section
namespace Page
open scoped Classical

private theorem lower_tolerance {A : Type} [Fintype A] (t : A → ℝ) (ht : ∀ i, 0 < t i) :
    ∃ z : ℝ, 0 < z ∧ ∀ i, z ≤ t i := by
  rcases isEmpty_or_nonempty A with hi | hn
  · exact ⟨1,zero_lt_one,fun i => isEmptyElim i⟩
  · obtain ⟨i,_,hle⟩ := exists_min_image univ t univ_nonempty
    exact ⟨t i,ht i,fun j => hle j (mem_univ _)⟩

variable {I : Type} [Fintype I] [DecidableEq I] {T : Config I} {d : ℝ}

private def zValue (T : Config I) (j : I) : Col ⊕ Fin 6 ⊕ Bool → ℝ
  | .inl c => T.z c j
  | .inr (.inl a) => T.w a j
  | .inr (.inr b) => signed T.amp b

private def kValue (T : Config I) (d : ℝ) (j : I) : Col ⊕ Fin 6 ⊕ Bool → ℝ
  | .inl c => entropy (shiftedP T d j) (T.z c j)
  | .inr (.inl a) => entropy (shiftedP T d j) (T.w a j)
  | .inr (.inr _) => Real.log 2

private def AtTilt (T : Config I) (d τ : ℝ) (n : ℕ) (j : I) (k : Col ⊕ Fin 6 ⊕ Bool) :=
  ∀ p D : ℝ, shiftedP T d j ≤ p → p ≤ 1 → 0 ≤ D → D ≤ 1 → n * |D-p| ≤ τ →
    factorTariff (power T d n j) p D (zValue T j k) n ≤
      Real.exp (shiftedT T d j * kValue T d j k + d)

private theorem tilt_exists (inp : Inputs) (h : Room T d) (j : I) (k : Col ⊕ Fin 6 ⊕ Bool) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ᶠ n : ℕ in atTop, AtTilt T d τ n j k := by
  refine inp.tilt (shiftedT T d j) (shiftedP T d j) (zValue T j k)
    (kValue T d j k) d (h.Tpos j) (h.min j) (h.Plt j) h.pos ?_
  rcases k with c|a|b
  · exact Or.inl ⟨h.zguard c j,h.approved.zle c j,rfl⟩
  · exact Or.inl ⟨h.wguard a j,h.approved.whi a j,rfl⟩
  · exact Or.inr ⟨by
      change |signed T.amp b| < shiftedP T d j
      unfold signed
      split <;> simp only [abs_neg,abs_of_nonneg h.approved.amplitude] <;> exact h.span j,rfl⟩

theorem fine_exists (inp : Inputs) (ha : T.certified) :
    ∃ d τ n, Fine T d τ n := by
  obtain ⟨d,h⟩ := room_exists ha
  obtain ⟨ε,he,hpoly⟩ := ha.approximation d h.pos
  choose u hup htest using fun z : I × (Col ⊕ Fin 6 ⊕ Bool) => tilt_exists inp h z.1 z.2
  obtain ⟨m,hmp,hm⟩ := lower_tolerance u hup
  let τ := min ε m
  have ht : 0 < τ := lt_min he hmp
  have hh : ∀ᶠ n : ℕ in atTop, ∀ j, 0 < power T d n j ∧ power T d n j ≤ 1 := by
    apply Filter.eventually_all.mpr
    intro j
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (shiftedT T d j))]
      with n hn
    change shiftedT T d j < (n:ℝ) at hn
    have hn' := (h.Tpos j).trans hn
    exact ⟨sub_pos.mpr ((div_lt_one hn').mpr hn),
      sub_le_self _ (div_nonneg (h.Tpos j).le hn'.le)⟩
  have hd : ∀ᶠ n : ℕ in atTop, 1/(n:ℝ) ≤ d := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1/d))] with n hn
    change 1/d < (n:ℝ) at hn
    have hn' := (one_div_pos.mpr h.pos).trans hn
    exact ((div_lt_iff₀' hn').mpr ((div_lt_iff₀ h.pos).mp hn)).le
  have hdev := Filter.eventually_all.mpr (fun j =>
    inp.deviation (shiftedT T d j) d (d/6) τ h.pos (h.Tlt j)
      (div_pos h.pos (by norm_num)) ht)
  have hshift := inp.shift (d/6) τ (div_pos h.pos (by norm_num)) ht
  have hu := Filter.eventually_all.mpr htest
  obtain ⟨n,hev,⟨hn,hdiag,hpow,hp,hdev,hsh,htil⟩⟩ :=
    (Nat.frequently_even.and_eventually ((eventually_gt_atTop (0:ℕ)).and
      (hd.and (hh.and (hpoly.and (hdev.and (hshift.and hu))))))).exists
  refine ⟨d,τ,n,h,ht,hn,hdiag,fun j => (hpow j).1,fun j => (hpow j).2,?_,?_,?_,hsh⟩
  · exact fun r x hr => hp r x (fun j => (hr j).trans (min_le_left _ _))
  · intro j z K hz p D hp₁ hp₂ hd₁ hd₂ hdiff
    have hgood (k : Col ⊕ Fin 6 ⊕ Bool) :=
      htil (j,k) p D hp₁ hp₂ hd₁ hd₂
        (hdiff.trans ((min_le_right _ _).trans (hm (j,k))))
    rcases hz with ⟨c,rfl,rfl⟩|⟨a,rfl,rfl⟩|⟨b,rfl,rfl⟩
    · exact hgood (.inl c)
    · exact hgood (.inr (.inl a))
    · exact hgood (.inr (.inr b))
  · intro j
    exact hdev j hev

end Page
