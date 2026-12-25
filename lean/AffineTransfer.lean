module

public import AffineCycle

@[expose] public section

/-! Transfer a comparison to a window with the same radius and additive constant. -/

open Finset
noncomputable section
namespace Page.Affine

private theorem transfer_read (S : Book) {n r : ℕ} (hr : r < 6*n) :
    InBook S n (readAt S r) := by
  refine ⟨r / 6, by omega, ?_⟩
  unfold readAt swap
  have cases : r % 6 = 0 ∨ r % 6 = 1 ∨ r % 6 = 2 ∨ r % 6 = 3 ∨ r % 6 = 4 ∨ r % 6 = 5 :=
    by omega
  rcases cases with h | h | h | h | h | h <;> rw [h]
  · exact ⟨Equiv.refl _, by intro c; fin_cases c <;> rfl⟩
  · exact ⟨Equiv.swap 1 2, by intro c; fin_cases c <;> rfl⟩
  · exact ⟨Equiv.swap 0 1, by intro c; fin_cases c <;> rfl⟩
  · exact ⟨(Equiv.swap 1 2).trans (Equiv.swap 0 1), by intro c; fin_cases c <;> rfl⟩
  · exact ⟨(Equiv.swap 0 1).trans (Equiv.swap 1 2), by intro c; fin_cases c <;> rfl⟩
  · exact ⟨Equiv.swap 0 2, by intro c; fin_cases c <;> rfl⟩

private def transferOff (v : Rates) (k : Orders) (d : Col) : ℝ :=
  ∑ c with d ≠ c, v c * k c

private theorem transfer_charge (v : Rates) (k : Orders) (d : Col) (m : ℕ) :
    charge v (fun c => if d = c then m else k c) = v d * m + transferOff v k d := by
  unfold charge transferOff
  rw [← add_sum_erase _ _ (mem_univ d), filter_ne]
  simp only [ite_true]
  congr 1
  apply sum_congr rfl
  intro c hc
  rw [ite_eq_right (Ne.symm (mem_erase.mp hc).1)]

variable {V : Type} {χ : V → V → Col} {Y Z : Finset V}
    {S : Book} {n : ℕ} {u : Rates} {k : Orders}

-- Keep the mixture unnormalised, so individual weights can vanish.
private theorem transfer_weighted (htight : Tight S n u χ Y k)
    {w : Mix} (hw : w.Valid n) (b : Orders) (hb : ∀ c, b c ≤ k c)
    (hz : Z ⊆ Y) (hne : Z.Nonempty) (hav : Avoids χ b Z) :
    w.sum * size Z ≤ charge (w.row S) b + w.sum * (size Y - charge u k) := by
  calc
    w.sum * size Z = ∑ i, w.weight i * size Z := by rw [Mix.sum, sum_mul]
    _ ≤ ∑ i, w.weight i * (charge (readAt S (w.ref i)) b + (size Y - charge u k)) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (htight _ (transfer_read S (hw i).1) b hb Z hz hne hav) (hw i).2
    _ = _ := by
      simp only [mul_add, sum_add_distrib, charge, Mix.row, Mix.sum, sum_mul, mul_sum, mul_assoc]
      rw [sum_comm]

-- Change just the active target. All other avoidance bounds restrict from Y.
private theorem transfer_column (htight : Tight S n u χ Y k) (hy : Avoids χ k Y)
    {w : Mix} (hw : w.Valid n) {t A L : ℝ} (ht : 0 < t) (hsum : w.sum = t)
    (d : Col) (hactive : w.row S d ≤ t * A)
    (hL : t * L = transferOff (w.row S) k d + t * (size Y - charge u k))
    (m : ℕ) (hm : m ≤ k d) (hz : Z ⊆ Y) (hne : Z.Nonempty) (hav : Avoid χ d m Z) :
    size Z ≤ A * m + L := by
  let b : Orders := fun c => if d = c then m else k c
  have hb : ∀ c, b c ≤ k c := by
    intro c
    by_cases h : d = c
    · subst c
      simpa only [b, ite_true] using hm
    · simp only [b, ite_eq_right h, le_refl]
  have hZ : Avoids χ b Z := by
    intro c
    by_cases h : d = c
    · subst c
      simpa only [b, ite_true] using hav
    · rw [show b c = k c from ite_eq_right h]
      exact fun B hB => hy c B (hB.trans hz)
  have h := transfer_weighted htight hw b hb hz hne hZ
  unfold b at h
  rw [hsum, transfer_charge] at h
  apply (mul_le_mul_iff_right₀ ht).mp
  rw [mul_add, hL, ← mul_assoc, ← add_assoc]
  exact h.trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right hactive (Nat.cast_nonneg m)) le_rfl) le_rfl)

-- Transpose the off-colour terms, then price each colour at its original order.
private theorem transfer_budget {I : Type} [Fintype I] (col : I → Col)
    (r : I → Rates) (t : I → ℝ) (a v u : Rates) (κ : ℝ) (k : Orders)
    (hb : ∀ c, a c + κ * v c + (∑ j with col j ≠ c, r j c) ≤
      (1 + κ + ∑ j, t j) * u c) :
    charge a k + κ * charge v k + (∑ j, transferOff (r j) k (col j)) ≤
      (1 + κ + ∑ j, t j) * charge u k := by
  have cross : (∑ j, transferOff (r j) k (col j)) =
      ∑ c, (∑ j with col j ≠ c, r j c) * k c := by
    simp only [transferOff, sum_mul]
    simp only [sum_filter]
    rw [sum_comm]
  rw [cross]
  simp only [charge, mul_sum, ← sum_add_distrib, ← mul_assoc, ← add_mul]
  exact sum_le_sum fun c _ => mul_le_mul_of_nonneg_right (hb c) (Nat.cast_nonneg _)

theorem window_transfer : Transfer := by
  intro I _ _ T S n u p ht hp hmatch hbal hest
  obtain ⟨κ, v, mix, hκ, hv, hvalid, hsum, hactive, hbudget⟩ := hbal
  obtain ⟨ρ, hρ, K, hK⟩ := hest
  refine ⟨ρ, hρ, K, ?_⟩
  intro V _ _ χ X Y k hsym hx hxy hav htight hdense
  have hy := hx.mono hxy
  let off := fun j => transferOff ((mix j).row S) k (T.col j)
  let L := fun j => (off j + T.t j * (size Y - charge u k)) / T.t j
  have hL (j : I) : T.t j * L j = off j + T.t j * (size Y - charge u k) :=
    mul_div_cancel₀ _ (ht j).ne'
  have hall : Allowed T χ L k X (fun _ => Y) := by
    refine ⟨hx, fun _ => hy, ?_, ?_, ?_⟩
    · exact fun c B hB => hav c B (hB.trans hxy)
    · exact fun j B hB => hav (T.col j) B (hB.trans (union_subset hxy Subset.rfl))
    · intro j m hm Z hz hne ha
      exact transfer_column htight hav (hvalid j) (ht j) (hsum j) (T.col j)
        ((hactive j).trans_eq (hmatch j)) (hL j) m hm hz hne ha
  have hd (j : I) : Dense χ (T.col j) (T.p j - ρ) X Y := by
    intro x hmem
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_right (hp j) ρ)
      (Nat.cast_nonneg _)).trans (hdense (T.col j) x hmem)
  have hcomp := hK V χ L k X (fun _ => Y) hsym hall hd
  have hdot : dot T.t L = (∑ j, off j) + (∑ j, T.t j) * (size Y - charge u k) := by
    simp only [dot, hL, sum_add_distrib, sum_mul]
  rw [hdot, ← sum_mul] at hcomp
  have hprice : charge T.a k + κ * charge v k + (∑ j, off j) ≤
      (1 + κ + ∑ j, T.t j) * charge u k :=
    transfer_budget T.col (fun j => (mix j).row S) T.t T.a v u κ k hbudget
  have haux := mul_le_mul_of_nonneg_left
    (htight v hv k (fun _ => le_rfl) Y Subset.rfl hy hav) hκ
  linarith only [hcomp, hprice, haux]

end Page.Affine
