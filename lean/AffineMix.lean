module

public import AffineRaw

@[expose] public section

/-! Interpret an accepted integer comparison at its exact product scale. -/

open Finset
namespace Page.Affine

private theorem mix_read (s : Data) (r : ℕ) (c : Col) :
    readAt (realBook s) r c = val (select s r c) := by
  unfold readAt swap select orient
  obtain ⟨d, hd⟩ : ∃ d : Fin 6, r % 6 = d.val := ⟨⟨_, Nat.mod_lt r (by decide)⟩, rfl⟩
  rw [hd]
  fin_cases d <;> fin_cases c <;> rfl

private theorem mix_mass (b : Blend) :
    b.mix.sum = (b.mass : ℝ) / 10^28 := by
  simp only [Mix.sum, Blend.mix, Fin.sum_univ_three, Blend.mass, Nat.cast_add, add_div]

private theorem mix_row (b : Blend) (s : Data) (c : Col) :
    b.mix.row (realBook s) c = (b.cost s c : ℝ) / 10^42 := by
  simp only [Mix.row, Blend.mix, Fin.sum_univ_three, mix_read, val,
    Blend.cost, Nat.cast_add, Nat.cast_mul]
  ring

variable {m : ℕ}

private theorem mix_sum_div (f : Fin m → ℝ) (d : ℝ) :
    (∑ j, f j) / d = ∑ j, f j / d := by
  simp only [div_eq_mul_inv, sum_mul]

/-- The raw sum skips the matching index using natural number equality. -/
private theorem mix_off (s : Data) (r : Raw m) (hm : m ≤ 3) (c : Col) :
    (∑ j with fixedCol hm j ≠ c, (r.comb j).mix.row (realBook s) c) =
      ((∑ j : Fin m, if j.val = c.val then 0 else (r.comb j).cost s c : ℕ) : ℝ) /
        10^42 := by
  rw [sum_filter, Nat.cast_sum, mix_sum_div]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : fixedCol hm j = c
  · have h : j.val = c.val := congrArg Fin.val hj
    simp [hj, h]
  · have h : j.val ≠ c.val := fun he => hj (Fin.ext he)
    simp [hj, h, mix_row]

private theorem mix_fee (s : Data) (r : Raw m) (hm : m ≤ 3) (c : Col) :
    r.a c + val r.aux * realBook s r.prev c +
      (∑ j with fixedCol hm j ≠ c, (r.comb j).mix.row (realBook s) c) =
    (rawFee s r c : ℝ) / 10^42 := by
  rw [mix_off, rawFee, Raw.a, realBook, unit]
  unfold val
  push_cast
  ring

private theorem mix_budget (s : Data) (i : ℕ) (r : Raw m) (c : Col) :
    (1 + val r.aux + ∑ j, r.t j) * realBook s i c =
      (((unit^2 + r.aux * unit + ∑ j, (r.comb j).mass) * s i c : ℕ) : ℝ) / 10^42 := by
  simp only [Raw.t, ← mix_sum_div, realBook, val, unit]
  push_cast
  ring

theorem mix_sound : MixClaim := by
  intro m s n i r hm ok
  simp only [verifyMix, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at ok
  obtain ⟨prev, blends, prices, active⟩ := ok
  refine ⟨?_, ?_, val r.aux, realBook s r.prev, fun j => (r.comb j).mix,
    ?_, ⟨r.prev, prev, Equiv.refl Col, fun _ => rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro c
    exact div_pos (Nat.cast_pos.mpr (prices c).1) (by positivity)
  · intro j
    exact div_pos (Nat.cast_pos.mpr (blends j).1) (by positivity)
  · unfold val
    positivity
  · intro j k
    refine ⟨(blends j).2 k, ?_⟩
    change 0 ≤ ((r.comb j).weight k : ℝ) / 10^28
    positivity
  · exact fun j => mix_mass (r.comb j)
  · intro j
    rw [mix_row, Raw.a]
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (active j (fixedCol hm j) rfl)) (by positivity)
  · intro c
    rw [mix_fee, mix_budget]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (prices c).2) (by positivity)

end Page.Affine
