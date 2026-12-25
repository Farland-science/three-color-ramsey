module

public import PageFine

@[expose] public section

/-! Decreasing an order by taking a monochromatic neighborhood.
An inactive pivot changes only the row set and the pivot color's order. -/
open Finset Real Profile Filter
noncomputable section
namespace Page
open scoped Classical

variable {V : Type} {χ : V → V → Col} {c : Col} {m : ℕ}
    {X Z : Finset V} {v : V}

theorem Avoid.sub (h : Avoid χ c m X) (hs : Z ⊆ X) :
    Avoid χ c m Z :=
  fun B hb => h B (hb.trans hs)

theorem Avoid.order (h : Avoid χ c m X) (hx : X.Nonempty) : 1 < m := by
  obtain ⟨x,hx⟩ := hx
  have ht : Mono χ c {x} := by
    intro v hv w hw hn
    exact False.elim (hn ((mem_singleton.mp hv).trans (mem_singleton.mp hw).symm))
  simpa using h {x} (singleton_subset_iff.mpr hx) ht

theorem near_sub (χ : V → V → Col) (c : Col) (v : V) (X : Finset V) :
    near χ c v X ⊆ X := filter_subset _ _

theorem Avoid.pivot [DecidableEq V] (h : Avoid χ c m X)
    (hs : ∀ x y, χ x y = χ y x) (hv : v ∈ X) (hz : Z ⊆ near χ c v X) :
    Avoid χ c (m-1) Z := by
  intro B hb hc
  have hB := hb.trans hz
  have hnot : v ∉ B := fun hmem => ((mem_filter.mp (hB hmem)).2.1) rfl
  have sub : insert v B ⊆ X := insert_subset hv (hB.trans (near_sub _ _ _ _))
  have hm : Mono χ c (insert v B) := by
    intro x hx y hy hxy
    rcases mem_insert.mp hx with rfl|hxb
    · have hy' := (mem_insert.mp hy).resolve_left (Ne.symm hxy)
      exact (mem_filter.mp (hB hy')).2.2
    · rcases mem_insert.mp hy with rfl|hy
      · rw [hs]; exact (mem_filter.mp (hB hxb)).2.2
      · exact hc _ hxb _ hy hxy
  have hu := h _ sub hm
  rw [card_insert_of_notMem hnot] at hu
  omega

theorem size_mono (hne : Z.Nonempty) (hs : Z ⊆ X) : size Z ≤ size X :=
  Real.log_le_log (by exact_mod_cast card_pos.mpr hne) (by exact_mod_cast card_le_card hs)

variable {I : Type} {T : Config I} {Y Y' : I → Finset V}
  {k : Orders} {L : I → ℝ}

def cutColumns (T : Config I) (χ : V → V → Col) (Y : I → Finset V) (v : V) (c : Col) : I → Finset V :=
  fun j => if T.col j = c then near χ c v (Y j) else Y j

def lowerOrder (k : Orders) (c : Col) : Orders := fun c' =>
  if c' = c then k c' - 1 else k c'

theorem cut_sub (T : Config I) (χ : V → V → Col) (Y : I → Finset V) (v : V) (c : Col)
    (j : I) : cutColumns T χ Y v c j ⊆ Y j := by
  unfold cutColumns
  split
  · exact near_sub _ _ _ _
  · exact Subset.rfl

variable [DecidableEq V]

theorem Allowed.columns (h : Allowed T.toTest χ L k X Y)
    (hsub : ∀ j, Y' j ⊆ Y j) (hne : ∀ j, (Y' j).Nonempty) : Allowed T.toTest χ L k X Y' where
  Xne := h.Xne
  Yne := hne
  rows := h.rows
  together j := (h.together j).sub (union_subset_union Subset.rfl (hsub j))
  bound j m hm Z hz := h.bound j m hm Z (hz.trans (hsub j))

theorem Allowed.neighborhood (h : Allowed T.toTest χ L k X Y)
    (hs : ∀ x y, χ x y = χ y x) (hv : v ∈ X) (hz : (near χ c v X).Nonempty)
    (hne : ∀ j, (cutColumns T χ Y v c j).Nonempty) :
    Allowed T.toTest χ L (lowerOrder k c) (near χ c v X) (cutColumns T χ Y v c) where
  Xne := hz
  Yne := hne
  rows a := by
    by_cases ha : a = c
    · subst a
      simpa only [lowerOrder,ite_true] using (h.rows c).pivot hs hv
        (show near χ c v X ⊆ near χ c v X from Subset.rfl)
    · simpa only [lowerOrder,ite_eq_right ha] using (h.rows a).sub (near_sub χ c v X)
  together j := by
    by_cases hj : T.col j = c
    · have hh := h.together j
      rw [hj] at hh
      simp only [cutColumns,hj,ite_true,lowerOrder]
      apply hh.pivot hs (mem_union_left _ hv)
      intro y hy
      rcases mem_union.mp hy with he|he
      · exact mem_filter.mpr ⟨mem_union_left _ (mem_filter.mp he).1,(mem_filter.mp he).2⟩
      · exact mem_filter.mpr ⟨mem_union_right _ (mem_filter.mp he).1,(mem_filter.mp he).2⟩
    · simp only [lowerOrder,ite_eq_right hj]
      exact (h.together j).sub (union_subset_union (near_sub _ _ _ _) (cut_sub _ _ _ _ _ _))
  bound j m hm Z hz := by
    have hle : lowerOrder k c (T.col j) ≤ k (T.col j) := by
      unfold lowerOrder
      split <;> omega
    exact h.bound j m (hm.trans hle) Z (hz.trans (cut_sub _ _ _ _ _ _))

end Page
