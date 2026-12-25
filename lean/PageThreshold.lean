module

public import PagePivot

@[expose] public section

/-! The row comparison uses induction on the sum of all current orders
and all active column sizes. The right-hand side is independent of row count. -/
open Finset Real Profile Filter
noncomputable section
namespace Page
open scoped Classical

variable {I V : Type} [Fintype I]

def height (k : Orders) (Y : I → Finset V) :=
  (∑ c, k c) + ∑ j, (Y j).card

def volume (Y : I → Finset V) : ℝ := ∑ j, size (Y j)

def ceiling (T : Config I) (d : ℝ) (n : ℕ) (L : I → ℝ) (k : Orders) (Y : I → Finset V) :=
  (n:ℝ) * Real.exp (charge T.a k + dot T.t L + d * volume Y)

def seed (T : Config I) (χ : V → V → Col) (d : ℝ) (j : I) (i y : V) :=
  bit χ (T.col j) i y - shiftedP T d j

def matrix (T : Config I) (χ : V → V → Col) (d : ℝ) (δ : I → ℝ) :=
  kernel (seed T χ d) δ

variable {k : Orders} {T : Config I} {L : I → ℝ} {χ : V → V → Col}
    {X : Finset V} {Y Y' : I → Finset V}
    {d τ : ℝ} {n : ℕ}

theorem ceiling_pos (h : 0 < n) (T : Config I) (d : ℝ)
    (L : I → ℝ) (k : Orders) (Y : I → Finset V) :
    0 < ceiling T d n L k Y :=
  mul_pos (Nat.cast_pos.mpr h) (Real.exp_pos _)

theorem height_cut (T : Config I) (χ : V → V → Col) (Y : I → Finset V)
    (v : V) (c : Col) (hc : 1 < k c) :
    height (lowerOrder k c) (cutColumns T χ Y v c) < height k Y := by
  apply Nat.add_lt_add_of_lt_of_le
  · apply sum_lt_sum
    · intro i _
      unfold lowerOrder
      split <;> omega
    · exact ⟨c,mem_univ _,by simp [lowerOrder]; omega⟩
  · exact sum_le_sum fun j _ => card_le_card (cut_sub T χ Y v c j)

theorem charge_lower (a : Rates) (k : Orders) (c : Col) (hc : 1 < k c) :
    charge a (lowerOrder k c) = charge a k - a c := by
  have he : (∑ i ∈ univ.erase c, a i * lowerOrder k c i) =
      ∑ i ∈ univ.erase c, a i * k i := by
    apply sum_congr rfl
    intro i hi
    rw [lowerOrder,ite_eq_right (mem_erase.mp hi).1]
  rw [charge,charge,← sum_erase_add _ _ (mem_univ c), ← sum_erase_add _ (fun i => a i*(k i:ℝ)) (mem_univ c)]
  rw [he,lowerOrder,ite_eq_left rfl,Nat.cast_sub (by omega : 1 ≤ k c),Nat.cast_one]
  ring

theorem ceiling_cut [DecidableEq I] (h : Fine T d τ n) (L : I → ℝ) (k : Orders) (Y : I → Finset V)
    (χ : V → V → Col) (v : V) (c : Col) (hc : 1 < k c)
    (hne : ∀ j, (cutColumns T χ Y v c j).Nonempty) :
    ceiling T d n L (lowerOrder k c) (cutColumns T χ Y v c) ≤
      Real.exp (-T.a c) * ceiling T d n L k Y := by
  have hv : volume (cutColumns T χ Y v c) ≤ volume Y :=
    sum_le_sum (fun j _ => size_mono (hne j) (cut_sub _ _ _ _ _ j))
  rw [ceiling,ceiling,charge_lower _ _ _ hc,mul_left_comm,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left hv h.pos.le]

theorem height_replace [DecidableEq I] (k : Orders) (Y : I → Finset V) (j : I)
    {S : Finset V} (hs : S ⊂ Y j) :
    height k (Function.update Y j S) < height k Y := by
  apply Nat.add_lt_add_left
  apply sum_lt_sum
  · intro i _
    by_cases hi : i = j
    · subst i; rw [Function.update_self]; exact (card_lt_card hs).le
    · rw [Function.update_of_ne hi]
  · exact ⟨j,mem_univ _,by rw [Function.update_self]; exact card_lt_card hs⟩

theorem ceiling_replace [DecidableEq I] (T : Config I) (d : ℝ) (n : ℕ)
    (L : I → ℝ) (k : Orders) (Y : I → Finset V) (j : I)
    {S : Finset V} (hs : S.Nonempty) (hy : (Y j).Nonempty) :
    ceiling T d n L k (Function.update Y j S) =
      ((S.card:ℝ)/(Y j).card)^d * ceiling T d n L k Y := by
  have hu : volume (Function.update Y j S) = volume Y + size S - size (Y j) := by
    have he : (∑ i ∈ univ.erase j, size (Function.update Y j S i)) =
        ∑ i ∈ univ.erase j, size (Y i) := by
      apply sum_congr rfl
      intro i hi
      rw [Function.update_of_ne (mem_erase.mp hi).1]
    rw [volume,volume,← sum_erase_add _ _ (mem_univ j),
      ← sum_erase_add _ (fun i => size (Y i)) (mem_univ j),he,Function.update_self]
    ring
  have hx : 0 < (S.card:ℝ) := by exact_mod_cast card_pos.mpr hs
  have hz : 0 < ((Y j).card:ℝ) := by exact_mod_cast card_pos.mpr hy
  rw [ceiling,ceiling,hu,Real.rpow_def_of_pos (div_pos hx hz),Real.log_div hx.ne' hz.ne',
    mul_left_comm,← Real.exp_add]
  unfold size
  congr 2
  ring

variable [DecidableEq V]

theorem column_cost [DecidableEq I] (h : Fine T d τ n) (hw : Allowed T.toTest χ L k X Y) :
    dot (shiftedT T d) (fun j => size (Y j)) ≤
      charge T.a k + dot T.t L + d * volume Y := by
  have hsub : (∑ j, T.a (T.col j) * k (T.col j)) ≤ charge T.a k := by
    rw [← sum_image (f:=fun c => T.a c * (k c:ℝ)) (s:=univ) h.approved.inj.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun c _ _ =>
      mul_nonneg (h.approved.apos c).le (Nat.cast_nonneg _)
  apply le_trans _ (add_le_add_left (add_le_add_left hsub (dot T.t L)) (d * volume Y))
  rw [dot,dot,volume,mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  have hm := hw.bound j (k (T.col j)) le_rfl (Y j) Subset.rfl (hw.Yne j)
    ((hw.together j).sub subset_union_right)
  rw [shiftedT,h.approved.matchPrice]
  linarith only [mul_le_mul_of_nonneg_left hm (h.approved.tpos j).le]

end Page
