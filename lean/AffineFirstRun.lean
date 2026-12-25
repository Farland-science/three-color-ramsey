module

public import AffineBook
public import AffineLinear

@[expose] public section

/-! List certificates for consecutive one-column indices. The left summand
carries a threshold for an empty region. The right carries a full record. -/
namespace Page.Affine

def l6row (prev aux r0 r1 r2 w0 w1 w2 a0 a1 a2 p y z : ℕ)
    (lp lm ly lr lz e1 e2 f : ℤ) : ℕ ⊕ Linear :=
  .inr ⟨⟨prev, aux, fun _ => ⟨![r0,r1,r2], ![w0,w1,w2]⟩, ![a0,a1,a2]⟩,
    p, y, z, lp, lm, ly, ⟨lr,lz⟩, e1, e2, f⟩

def l6test (i : ℕ) : ℕ ⊕ Linear → Bool :=
  Sum.elim (emptyTest data i) (linearTest data 1414 i)

private theorem l6test_sound (i : ℕ) (w : ℕ ⊕ Linear)
    (h : l6test i w = true) : LinearProof data 1414 i := by
  cases w with
  | inl p => exact Or.inl ⟨p, h⟩
  | inr l => exact Or.inr ⟨l, h⟩

def L6Covers (a b : ℕ) : Prop :=
  ∀ i, a ≤ i → i < b → LinearProof data 1414 i

theorem l6join {a b c : ℕ} (ab : L6Covers a b) (bc : L6Covers b c) :
    L6Covers a c := by
  intro i ha hc
  rcases Nat.lt_or_ge i b with h | h
  · exact ab i ha h
  · exact bc i h hc

noncomputable def l6run : List (ℕ ⊕ Linear) → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun w _ rest i => l6test i w && rest (i+1))

theorem l6accept (ws : List (ℕ ⊕ Linear)) (a : ℕ)
    (h : l6run ws a = true) : L6Covers a (a + ws.length) := by
  induction ws generalizing a with
  | nil =>
    intro i ha hb
    exact (Nat.not_lt_of_ge ha hb).elim
  | cons w ws ih =>
    change (l6test a w && l6run ws (a+1)) = true at h
    obtain ⟨hw,hs⟩ := (Bool.and_eq_true _ _).mp h
    intro i ha hb
    rcases Nat.eq_or_lt_of_le ha with rfl | hi
    · exact l6test_sound _ w hw
    · apply ih (a+1) hs i hi
      rw [List.length_cons] at hb
      omega

end Page.Affine
