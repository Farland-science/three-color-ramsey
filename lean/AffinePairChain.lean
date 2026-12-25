module

public import AffinePair

@[expose] public section

/-! L9. A nonempty list of checked bands covers a closed interval.
Each join checks equality on the integer grid. The last band must end at H. -/
namespace Page.Affine

def dualChain (s : Data) (n i S H : ℕ) (b : Band) (bs : List Band) : Bool :=
  bs.foldr (fun c rest a =>
      checkBand s n i S a && decide (a.h = c.l) && rest c)
    (fun a => checkBand s n i S a && decide (a.h = H)) b

private theorem dualCover {s : Data} {n i S H : ℕ} {b : Band} {bs : List Band}
    (ok : dualChain s n i S H b bs = true) (u : ℝ)
    (lo : (fraction b.l).val ≤ u) (hi : u ≤ (fraction H).val) :
    ∃ a, checkBand s n i S a = true ∧ (fraction a.l).val ≤ u ∧ u ≤ (fraction a.h).val := by
  induction bs generalizing b with
  | nil =>
    change (checkBand s n i S b && decide (b.h = H)) = true at ok
    rw [Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ⟨b, ok.1, lo, by rw [ok.2]; exact hi⟩
  | cons c cs ih =>
    change (checkBand s n i S b && decide (b.h = c.l) && dualChain s n i S H c cs) = true at ok
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ok
    rcases le_total u (fraction b.h).val with h | h
    · exact ⟨b, ok.1.1, lo, h⟩
    · rw [ok.1.2] at h
      exact ih ok.2 h

def dualTest (s : Data) (n i S H : ℕ) (b : Band) (bs : List Band) : Bool :=
  verify2 s i S H && decide (S = 2*b.l) && dualChain s n i S H b bs

theorem dualAccept (s : Data) (n i S H : ℕ) (b : Band) (bs : List Band)
    (ok : dualTest s n i S H b bs = true) : PairProof s n i := by
  rw [dualTest, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ok
  refine ⟨S, H, ok.1.1, ?_⟩
  intro u lo hi
  have start : (fraction S).val / 2 = (fraction b.l).val := by
    rw [ok.1.2, fraction, fraction, Checked.scalar_val, Checked.scalar_val]
    push_cast
    ring
  rw [start] at lo
  exact dualCover ok.2 u lo hi

def dualRows (s : Data) (n lo hi : ℕ) : Prop :=
  ∀ i : ℕ, lo ≤ i → i < hi → PairProof s n i

theorem dualSingleton {s : Data} {n i : ℕ} (h : PairProof s n i) :
    dualRows s n i (i+1) := by
  intro j a b
  exact (Nat.le_antisymm a (Nat.le_of_lt_succ b)) ▸ h

theorem dualAppend {s : Data} {n lo m hi : ℕ}
    (left : dualRows s n lo m) (right : dualRows s n m hi) : dualRows s n lo hi := by
  intro i a b
  exact (Nat.lt_or_ge i m).elim (left i a) (fun h => right i h b)

end Page.Affine
