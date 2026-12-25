module

public import AffineCycle

@[expose] public section

/-!
The row windows yield one bound for all orders and all orientations of the book.
Only the centers used for compactness include the missing diagonal mass.

The recoloring, pivot and degree partition arguments adapt the private proof
steps and conventions of PageReorder, PagePivot, PageThreshold and PageEndCase.
-/
open Finset Real
noncomputable section
namespace Page.Affine
open scoped Classical

variable {S : Book} {n : ℕ} {u : Rates}
    {V : Type} {χ : V → V → Col} {X Y : Finset V} {k : Orders}

section Relabel

-- σ takes new colors to old colors.
private def closingColor (σ : Equiv.Perm Col) (χ : V → V → Col) (x y : V) : Col :=
  σ.symm (χ x y)

private theorem closingSym (σ : Equiv.Perm Col) (hs : ∀ x y, χ x y = χ y x) :
    ∀ x y, closingColor σ χ x y = closingColor σ χ y x :=
  fun x y => congrArg σ.symm (hs x y)

private theorem closingAvoid (σ : Equiv.Perm Col) (ha : Avoids χ k Y) :
    Avoids (closingColor σ χ) (k ∘ σ) Y := by
  intro c B hB hm
  exact ha (σ c) B hB fun x hx y hy hxy =>
    (Equiv.symm_apply_eq σ).mp (hm x hx y hy hxy)

private theorem closingDense (σ : Equiv.Perm Col) (c : Col) (p : ℝ)
    (hd : Dense χ (σ c) p X Y) : Dense (closingColor σ χ) c p X Y := by
  have h (x y : V) : IsEdge (closingColor σ χ) c x y ↔ IsEdge χ (σ c) x y := by
    rw [IsEdge, IsEdge, closingColor, Equiv.symm_apply_eq]
  have hn (x : V) : near (closingColor σ χ) c x Y = near χ (σ c) x Y := by
    ext y
    simp only [near, mem_filter, h]
  simpa only [Dense, hn] using hd

private theorem closingBook (σ : Equiv.Perm Col) (hu : InBook S n u) :
    InBook S n (u ∘ σ) := by
  obtain ⟨i, hi, τ, hτ⟩ := hu
  exact ⟨i, hi, σ.trans τ, fun c => hτ (σ c)⟩

private theorem closingCharge (σ : Equiv.Perm Col) (v : Rates) (m : Orders) :
    charge (v ∘ σ) (m ∘ σ) = charge v m :=
  Equiv.sum_comp σ (fun c => v c * (m c : ℝ))

private theorem closingShift (σ : Equiv.Perm Col) (v : Rates) (m : Orders) :
    charge v (m ∘ σ) = charge (v ∘ σ.symm) m := by
  simpa only [Function.comp_def, Equiv.symm_apply_apply]
    using closingCharge σ (v ∘ σ.symm) m

private theorem closingTight (σ : Equiv.Perm Col) (ht : Tight S n u χ Y k) :
    Tight S n (u ∘ σ) (closingColor σ χ) Y (k ∘ σ) := by
  intro v hv m hm Z hZY hZ ha
  have hmk : ∀ c, (m ∘ σ.symm) c ≤ k c := by
    intro c
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hm (σ.symm c)
  have haz : Avoids χ (m ∘ σ.symm) Z := by
    have back : closingColor σ.symm (closingColor σ χ) = χ := by
      funext x y
      exact σ.apply_symm_apply (χ x y)
    rw [← back]
    exact closingAvoid σ.symm ha
  rw [closingCharge, ← closingCharge σ.symm v m]
  exact ht _ (closingBook σ.symm hv) _ hmk Z hZY hZ haz

theorem permute_window : PermutationClaim := by
  intro S n u p σ hu hw
  obtain ⟨r, hr, C, hC⟩ := hw
  refine ⟨r, hr, C, ?_⟩
  intro V _ _ χ X Y k hs hX hXY ha ht hd
  have he : u ∘ σ = u := funext hu
  have ht' := closingTight σ ht
  rw [he] at ht'
  have hb := hC V (closingColor σ χ) X Y (k ∘ σ) (closingSym σ hs) hX hXY
    (closingAvoid σ ha) ht' (fun c => closingDense σ c _ (hd (σ c)))
  have hc := closingCharge σ u k
  rw [he] at hc
  rwa [hc] at hb

-- Minimizing over permuted targets lets the selected row stay in its original order.
private theorem closingMin (S : Book) (hn : 0 < n) (k : Orders) :
    ∃ i < n, ∃ σ : Equiv.Perm Col, ∀ v, InBook S n v →
      charge (S i) (k ∘ σ) ≤ charge v k := by
  let cost (x : Fin n × Equiv.Perm Col) := charge (S x.1) (k ∘ x.2)
  have ne : (univ : Finset (Fin n × Equiv.Perm Col)).Nonempty :=
    ⟨(⟨0, hn⟩, Equiv.refl _), mem_univ _⟩
  obtain ⟨⟨i, σ⟩, _, hmin⟩ := univ.exists_min_image cost ne
  refine ⟨i, i.isLt, σ, ?_⟩
  rintro v ⟨j, hj, τ, hv⟩
  have he : v = S j ∘ τ := funext hv
  rw [he]
  exact (hmin (⟨j, hj⟩, τ.symm) (mem_univ _)).trans_eq (closingShift τ.symm (S j) k)

end Relabel

section Cover

private def closingSimplex : Set Rates :=
  Set.Icc 0 1 ∩ {p | ∑ c, p c = 1}

private theorem closingCompact : IsCompact closingSimplex := by
  apply isCompact_Icc.inter_right
  exact isClosed_eq (continuous_finsetSum _ (fun c _ => continuous_apply c)) continuous_const

private def closingRate (χ : V → V → Col) (Y : Finset V) (x : V) : Rates :=
  fun c => (near χ c x Y).card / (Y.card : ℝ)

private def closingCenter (χ : V → V → Col) (Y : Finset V) (x : V) : Rates :=
  fun c => closingRate χ Y x c + if c = 0 then 1 / (Y.card : ℝ) else 0

private theorem closingPartition [DecidableEq V] (χ : V → V → Col) {x : V} (hx : x ∈ Y) :
    (∑ c, (near χ c x Y).card) + 1 = Y.card := by
  have h : ∀ c, near χ c x Y = (Y.erase x).filter (fun w => χ x w = c) := by
    intro c
    ext w
    simp only [near, mem_filter, IsEdge, mem_erase]
    exact ⟨fun ⟨hy, hne, hc⟩ => ⟨⟨hne.symm, hy⟩, hc⟩,
      fun ⟨⟨hne, hy⟩, hc⟩ => ⟨hy, hne.symm, hc⟩⟩
  simp_rw [h]
  rw [sum_card_fiberwise_eq_card_filter]
  simpa using card_erase_add_one hx

private theorem closingCenterMem [DecidableEq V] (χ : V → V → Col) {x : V} (hx : x ∈ Y) :
    closingCenter χ Y x ∈ closingSimplex := by
  have hn : 0 < (Y.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨x, hx⟩)
  have hs : ∑ c, closingCenter χ Y x c = 1 := by
    have h : (↑(∑ c, (near χ c x Y).card) : ℝ) + 1 = Y.card := by
      exact_mod_cast closingPartition χ hx
    simp only [closingCenter, closingRate, sum_add_distrib, sum_ite_eq', mem_univ, ite_true,
      div_eq_mul_inv, ← sum_mul, ← Nat.cast_sum, ← add_mul, h, mul_inv_cancel₀ hn.ne']
  have hpos : ∀ c, 0 ≤ closingCenter χ Y x c := by
    intro c
    unfold closingCenter closingRate
    split <;> positivity
  refine ⟨⟨hpos, fun c => ?_⟩, hs⟩
  exact (single_le_sum (fun i _ => hpos i) (mem_univ c)).trans_eq hs

private def closingCaps (u : Rates) (χ : V → V → Col) (Y : Finset V) : Prop :=
  ∀ x ∈ Y, ∀ c, closingRate χ Y x c < exp (-u c)

private def closingLocal (S : Book) (n : ℕ) (u p : Rates) (r E : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (χ : V → V → Col)
    (X Y : Finset V) (k : Orders),
    (∀ x y, χ x y = χ y x) → X.Nonempty → X ⊆ Y → Avoids χ k Y →
    Tight S n u χ Y k → closingCaps u χ Y →
    (∀ x ∈ X, ∀ c, p c - r ≤ closingRate χ Y x c) → size X ≤ charge u k + E

-- A center outside Region need not support a window. There is an open
-- neighborhood where even the lower threshold exceeds a degree cap.
private theorem closingLocalExists (hw : ∀ p, Region u p → Window S n u p)
    (p : Rates) (hp : p ∈ closingSimplex) :
    ∃ r : ℝ, 0 < r ∧ ∃ E : ℝ, closingLocal S n u p r E := by
  by_cases h : ∀ c, p c ≤ exp (-u c)
  · obtain ⟨r, hr, E, hE⟩ := hw p ⟨hp.1.1, hp.2, h⟩
    refine ⟨r, hr, E, ?_⟩
    intro V _ _ χ X Y k hs hX hXY ha ht _ hbox
    have hn : 0 < (Y.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr (hX.mono hXY))
    exact hE V χ X Y k hs hX hXY ha ht fun c x hx =>
      (le_div_iff₀ hn).mp (hbox x hx c)
  · obtain ⟨c, hc⟩ := not_forall.mp h
    have he := lt_of_not_ge hc
    refine ⟨(p c - exp (-u c)) / 2, half_pos (sub_pos.mpr he), 0, ?_⟩
    intro V _ _ χ X Y k _ hX hXY _ _ hcap hbox
    obtain ⟨x, hx⟩ := hX
    linarith only [he, hbox x hx c, hcap x (hXY hx) c]

private def closingBound (S : Book) (n : ℕ) (u : Rates) (B : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (χ : V → V → Col)
    (Y : Finset V) (k : Orders),
    (∀ x y, χ x y = χ y x) → Y.Nonempty → Avoids χ k Y →
    Tight S n u χ Y k → closingCaps u χ Y → size Y ≤ charge u k + B

private theorem closingCover (compact : CoverClaim) (hu : ∀ c, 0 < u c)
    (hw : ∀ p, Region u p → Window S n u p) : ∃ B, closingBound S n u B := by
  obtain ⟨ρ, hρ, B, hB⟩ := compact closingSimplex closingCompact
    (closingLocal S n u) (closingLocalExists hw)
  refine ⟨max (log (1 / ρ)) B, ?_⟩
  intro V _ _ χ Y k hs hY ha ht hcap
  have hn : 0 < (Y.card : ℝ) := Nat.cast_pos.mpr hY.card_pos
  rcases le_or_gt (Y.card : ℝ) (1 / ρ) with hsmall | hlarge
  · have hm : 0 ≤ charge u k :=
      sum_nonneg fun c _ => mul_nonneg (hu c).le (Nat.cast_nonneg _)
    exact (log_le_log hn hsmall).trans
      ((le_max_left _ _).trans (le_add_of_nonneg_left hm))
  have hclose : 1 / (Y.card : ℝ) < ρ := (one_div_lt hn hρ).mpr hlarge
  refine (hB V Y (closingRate χ Y) (charge u k) hY ?_ ?_).trans
    (add_le_add le_rfl (le_max_right _ _))
  · intro x hx
    refine ⟨closingCenter χ Y x, closingCenterMem χ hx, ?_⟩
    intro c
    rw [abs_sub_comm, closingCenter, add_sub_cancel_left]
    split
    · rwa [abs_of_pos (one_div_pos.mpr hn)]
    · rwa [abs_zero]
  · intro p _ r E hR X hXY hX hbox
    exact hR V χ X Y k hs hX hXY ha ht hcap hbox

private theorem closingUniform (compact : CoverClaim) (hn : 0 < n) (hp : PositiveBook S n)
    (hw : ∀ i < n, ∀ p, Region (S i) p → Window S n (S i) p) :
    ∃ B, ∀ i < n, closingBound S n (S i) B := by
  obtain ⟨b, hb⟩ := Classical.axiomOfChoice fun i : Fin n =>
    closingCover compact (hp i i.isLt) (hw i i.isLt)
  have ne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, mem_univ _⟩
  obtain ⟨j, _, hmax⟩ := univ.exists_max_image b ne
  refine ⟨b j, ?_⟩
  intro i hi V _ _ χ Y k hs hY ha ht hcap
  exact (hb ⟨i, hi⟩ V χ Y k hs hY ha ht hcap).trans
    (add_le_add le_rfl (hmax _ (mem_univ _)))

end Cover

section Pivot

private def closingLower (k : Orders) (c : Col) : Orders :=
  fun i => if i = c then k i - 1 else k i

private theorem closingOrder (ha : Avoids χ k Y) (hY : Y.Nonempty) (c : Col) :
    1 < k c := by
  obtain ⟨x, hx⟩ := hY
  have hm : Mono χ c {x} := by
    intro v hv w hw hne
    exact (hne ((mem_singleton.mp hv).trans (mem_singleton.mp hw).symm)).elim
  simpa using ha c {x} (singleton_subset_iff.mpr hx) hm

private theorem closingPivot [DecidableEq V] (hs : ∀ v w, χ v w = χ w v)
    (ha : Avoids χ k Y) {x : V} (hx : x ∈ Y) (c : Col) :
    Avoids χ (closingLower k c) (near χ c x Y) := by
  intro i B hB hm
  have sub : B ⊆ Y := hB.trans (filter_subset _ _)
  by_cases hi : i = c
  · subst i
    have hnot : x ∉ B := fun h => (mem_filter.mp (hB h)).2.1 rfl
    have he : Mono χ c (insert x B) := by
      intro v hv w hw hvw
      rcases mem_insert.mp hv with rfl | hvb
      · have hw' := (mem_insert.mp hw).resolve_left (Ne.symm hvw)
        exact (mem_filter.mp (hB hw')).2.2
      · rcases mem_insert.mp hw with rfl | hwb
        · rw [hs]
          exact (mem_filter.mp (hB hvb)).2.2
        · exact hm _ hvb _ hwb hvw
    have h := ha c _ (insert_subset hx sub) he
    rw [card_insert_of_notMem hnot] at h
    rw [closingLower, ite_eq_left rfl]
    omega
  · rw [closingLower, ite_eq_right hi]
    exact ha i B sub hm

private theorem closingDrop (u : Rates) (k : Orders) (c : Col) (hc : 1 < k c) :
    (∑ i, closingLower k c i) < (∑ i, k i) ∧
    charge u (closingLower k c) = charge u k - u c := by
  constructor
  · apply sum_lt_sum
    · intro i _
      unfold closingLower
      split <;> omega
    · exact ⟨c, mem_univ _, by simp [closingLower]; omega⟩
  · have he : (∑ i ∈ univ.erase c, u i * closingLower k c i) =
        ∑ i ∈ univ.erase c, u i * k i := by
      apply sum_congr rfl
      intro i hi
      rw [closingLower, ite_eq_right (mem_erase.mp hi).1]
    rw [charge, charge, ← sum_erase_add _ _ (mem_univ c),
      ← sum_erase_add _ (fun i => u i * (k i : ℝ)) (mem_univ c)]
    rw [he, closingLower, ite_eq_left rfl, Nat.cast_sub (by omega : 1 ≤ k c), Nat.cast_one]
    ring

end Pivot

section Contraction

-- A hypothetical failure has larger excess than every instance of strictly
-- smaller total order. At this stage the coloring has already been relabeled.
private def closingBelow (S : Book) (n : ℕ) (χ : V → V → Col) (k : Orders) (E : ℝ) : Prop :=
  ∀ v, InBook S n v → ∀ m : Orders, (∑ c, m c) < (∑ c, k c) →
    ∀ Z : Finset V, Z.Nonempty → Avoids χ m Z → size Z < charge v m + E

private theorem closingAtMin
    (hmin : ∀ v, InBook S n v → charge u k ≤ charge v k)
    (hbelow : closingBelow S n χ k (size Y - charge u k)) :
    Tight S n u χ Y k := by
  intro v hv m hm Z hZY hZ ha
  by_cases h : m = k
  · subst m
    have hz : size Z ≤ size Y :=
      log_le_log (Nat.cast_pos.mpr hZ.card_pos) (Nat.cast_le.mpr (card_le_card hZY))
    linarith only [hz, hmin v hv]
  · have hlt : (∑ c, m c) < (∑ c, k c) := by
      apply sum_lt_sum (fun c _ => hm c)
      have hne : ¬ ∀ c, m c = k c := fun e => h (funext e)
      obtain ⟨c, hc⟩ := not_forall.mp hne
      exact ⟨c, mem_univ _, lt_of_le_of_ne (hm c) hc⟩
    exact (hbelow v hv m hlt Z hZ ha).le

private theorem closingDegrees [DecidableEq V] (hu : InBook S n u)
    (hs : ∀ x y, χ x y = χ y x) (ha : Avoids χ k Y)
    (hbelow : closingBelow S n χ k (size Y - charge u k)) :
    closingCaps u χ Y := by
  intro x hx c
  have hn : 0 < (Y.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨x, hx⟩)
  rcases (near χ c x Y).eq_empty_or_nonempty with hempty | hne
  · rw [closingRate, hempty, card_empty, Nat.cast_zero, zero_div]
    exact exp_pos _
  obtain ⟨hlt, he⟩ := closingDrop u k c (closingOrder ha ⟨x, hx⟩ c)
  have hz := hbelow u hu _ hlt _ hne (closingPivot hs ha hx c)
  rw [he] at hz
  have hlog : size (near χ c x Y) < -u c + size Y := by linarith only [hz]
  rw [closingRate, div_lt_iff₀ hn]
  have hcard := (log_lt_iff_lt_exp (Nat.cast_pos.mpr hne.card_pos)).mp hlog
  rwa [exp_add, size, exp_log hn] at hcard

private theorem closingRow (hu : InBook S n u) (B : ℝ) (hb : closingBound S n u B)
    [Fintype V] [DecidableEq V] (hs : ∀ x y, χ x y = χ y x) (hY : Y.Nonempty)
    (ha : Avoids χ k Y) (hmin : ∀ v, InBook S n v → charge u k ≤ charge v k)
    (ih : ∀ v, InBook S n v → ∀ m : Orders, (∑ c, m c) < (∑ c, k c) →
      ∀ Z : Finset V, Z.Nonempty → Avoids χ m Z → size Z ≤ charge v m + B) :
    size Y ≤ charge u k + B := by
  apply le_of_not_gt
  intro h
  have he : B < size Y - charge u k := by linarith only [h]
  have hbelow : closingBelow S n χ k (size Y - charge u k) := by
    intro v hv m hlt Z hZ haz
    exact lt_of_le_of_lt (ih v hv m hlt Z hZ haz) (add_lt_add_of_le_of_lt le_rfl he)
  exact h.not_ge (hb V χ Y k hs hY ha (closingAtMin hmin hbelow)
    (closingDegrees hu hs ha hbelow))

private theorem closingMember {i : ℕ} (S : Book) (hi : i < n) : InBook S n (S i) :=
  ⟨i, hi, Equiv.refl _, fun _ => rfl⟩

private theorem closingInduct (hn : 0 < n) (B : ℝ)
    (hb : ∀ i < n, closingBound S n (S i) B) (V : Type) [Fintype V] [DecidableEq V] :
    ∀ d : ℕ, ∀ k : Orders, (∑ c, k c) = d → ∀ (χ : V → V → Col) (Y : Finset V),
    (∀ x y, χ x y = χ y x) → Y.Nonempty → Avoids χ k Y →
    ∀ u, InBook S n u → size Y ≤ charge u k + B := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro k hd χ Y hs hY ha u hu
    obtain ⟨i, hi, σ, hmin⟩ := closingMin S hn k
    have hd' : (∑ c, (k ∘ σ) c) = d := (Equiv.sum_comp σ k).trans hd
    refine le_trans ?_ (add_le_add (hmin u hu) (le_refl B))
    apply closingRow (closingMember S hi) B (hb i hi) (closingSym σ hs) hY (closingAvoid σ ha)
    · intro v hv
      rw [closingShift σ v k]
      exact hmin _ (closingBook σ.symm hv)
    · intro v hv m hlt Z hZ haz
      exact ih _ (hlt.trans_eq hd') m rfl _ Z (closingSym σ hs) hZ haz v hv

end Contraction

theorem close (compact : Page.CoverClaim) : Closed := by
  intro S n hn hp hw
  obtain ⟨B, hb⟩ := closingUniform compact hn hp hw
  intro i hi
  refine ⟨B, ?_⟩
  intro V _ _ χ Y k hs hY ha
  exact closingInduct hn B hb V _ k rfl χ Y hs hY ha _ (closingMember S hi)

/-- Retain the single constant constructed before induction for the whole
collection of prices, including every permutation of each price vector. -/
theorem close_uniform (compact : CoverClaim) (hn : 0 < n) (hp : PositiveBook S n)
    (hw : ∀ i < n, ∀ p, Region (S i) p → Window S n (S i) p) :
    ∃ C : ℝ, ∀ (V : Type) [Fintype V] [DecidableEq V]
      (χ : V → V → Col) (Y : Finset V) (k : Orders), (∀ x y, χ x y = χ y x) →
      Y.Nonempty → Avoids χ k Y →
      ∀ u, InBook S n u → size Y ≤ charge u k + C := by
  obtain ⟨B, hb⟩ := closingUniform compact hn hp hw
  exact ⟨B, fun V _ _ χ Y k hs hY ha => closingInduct hn B hb V _ k rfl χ Y hs hY ha⟩

end Page.Affine
