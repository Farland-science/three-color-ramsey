module

public import AffBounds

@[expose] public section

/-! A dyadic certificate implies the original polynomial bound on its
whole triangular domain. -/
namespace Page.Affine

theorem face_rule
    (cert : ∀ (o : Fin 3) (i : Fin 10),
      Box.Certified (faceData o i).2 (faceData o i).1 0 0 1) : FacesClaim := by
  have hp : ∀ o i, 0 < (faceData o i).1 := by decide +kernel
  intro o i a t ha hat ht
  have hh := hp o i
  have h := Box.original (faceData o i).2 (Int.natCast_pos.mpr hh) (cert o i) a t ha hat ht
  rw [Int.cast_natCast] at h
  rw [face,div_lt_iff₀ (Nat.cast_pos.mpr hh),mul_comm]
  exact h

end Page.Affine
