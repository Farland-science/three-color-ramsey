module

public import PageThreshold

@[expose] public section

/-! If the finite bound fails, a least-height counterexample attains a
maximum over all column laws and shifts. Its restrictions then have the
strict price reductions used by the variational argument. -/
open Finset Real Profile Filter
noncomputable section
namespace Page
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    {T : Config I} {χ : V → V → Col} {L : I → ℝ} {k : Orders}
    {X : Finset V} {Y : I → Finset V} {d τ : ℝ} {n : ℕ}

omit [DecidableEq V] in
theorem Supported.nonempty {ν : Law V} {Y : Finset V} (h : Supported ν Y) :
    Y.Nonempty := by
  by_contra he
  have hz : ∑ i, ν.w i = 0 :=
    sum_eq_zero fun i _ => h i (fun hi => he ⟨i,hi⟩)
  exact one_ne_zero (ν.total.symm.trans hz)

omit [DecidableEq I] [DecidableEq V] in
theorem row_nn (B : I → V → V → ℝ) (ν : I → Law V) (h : I → ℝ) (n : ℕ)
    (i : V) : 0 ≤ row n B ν h i :=
  prod_nonneg fun _ _ => pow_nonneg (le_max_left _ _) _

omit [DecidableEq I] [DecidableEq V] in
theorem rows_nn (B : I → V → V → ℝ) (ν : I → Law V) (h : I → ℝ) (n : ℕ)
    (X : Finset V) : 0 ≤ rows n B ν h X :=
  sum_nonneg fun i _ => row_nn B ν h n i

def Bounded (T : Config I) (χ : V → V → Col) (L : I → ℝ) (d : ℝ) (n : ℕ)
    (k : Orders) (X : Finset V) (Y : I → Finset V) : Prop :=
  ∀ (ν : I → Law V) (δ : I → ℝ), Admissible Y ν δ →
    merit n (seed T χ d) ν (power T d n) δ X ≤ ceiling T d n L k Y

structure Extremal (T : Config I) (χ : V → V → Col) (d τ : ℝ) (n : ℕ)
    (X : Finset V) (Y : I → Finset V) (ν : I → Law V) (δ : I → ℝ) : Prop
    extends Fine T d τ n where
  Xne : X.Nonempty
  supp : ∀ j, Supported (ν j) (Y j)
  sh : ∀ j, 0 < δ j ∧ δ j ≤ 1
  rpos : 0 < rows n (matrix T χ d δ) ν (power T d n) X
  major : (n:ℝ) * Real.exp (dot (shiftedT T d) (fun j => size (Y j))) ≤
    rows n (matrix T χ d δ) ν (power T d n) X
  peak : ∀ (ν' : I → Law V) (δ' : I → ℝ), Admissible Y ν' δ' →
    merit n (seed T χ d) ν' (power T d n) δ' X ≤ merit n (seed T χ d) ν (power T d n) δ X
  restrict : ∀ j, ∀ S ⊆ Y j, S.Nonempty →
    ∀ ν' : I → Law V, (∀ l, Supported (ν' l) (Function.update Y j S l)) →
    rows n (matrix T χ d δ) ν' (power T d n) X ≤
      ((S.card:ℝ)/(Y j).card)^d * rows n (matrix T χ d δ) ν (power T d n) X
  pivot : ∀ v ∈ X, ∀ c, ∀ ν' : I → Law V,
    (∀ l, Supported (ν' l) (cutColumns T χ Y v c l)) →
    rows n (matrix T χ d δ) ν' (power T d n) (near χ c v X) ≤
      Real.exp (-T.a c) * rows n (matrix T χ d δ) ν (power T d n) X

def Exclusion (T : Config I) (d τ : ℝ) (n : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (χ : V → V → Col)
    (X : Finset V) (Y : I → Finset V) (ν : I → Law V) (δ : I → ℝ),
    Extremal T χ d τ n X Y ν δ → False

omit [DecidableEq I] [DecidableEq V] in
private theorem reprice {δ : I → ℝ} (hd : ∀ j, 0 < δ j) (K : ℝ)
    (ν' ν : I → Law V) (Z X : Finset V)
    (hu : merit n (seed T χ d) ν' (power T d n) δ Z ≤
      K * merit n (seed T χ d) ν (power T d n) δ X) :
    rows n (matrix T χ d δ) ν' (power T d n) Z ≤
      K * rows n (matrix T χ d δ) ν (power T d n) X := by
  have hp := pow_pos (prod_pos (s:=univ) (fun j _ => hd j)) n
  apply le_of_mul_le_mul_left _ hp
  rw [mul_left_comm]
  exact hu

theorem bounded (inp : Inputs) (fine : Fine T d τ n) (deny : Exclusion T d τ n)
    (sym : ∀ v w, χ v w = χ w v) (good : Allowed T.toTest χ L k X Y) :
    Bounded T χ L d n k X Y := by
  suffices ∀ m : ℕ, ∀ (k : Orders) (X : Finset V) (Y : I → Finset V),
      height k Y = m → Allowed T.toTest χ L k X Y → Bounded T χ L d n k X Y from
    this _ k X Y rfl good
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro k X Y hm hg
    obtain ⟨ν,δ,hOk,hpeak⟩ := inp.maximum n (seed T χ d) (power T d n) X Y fine.hpos hg.Yne
    suffices merit n (seed T χ d) ν (power T d n) δ X ≤ ceiling T d n L k Y from
      fun ν' δ' ha => (hpeak ν' δ' ha).trans this
    by_contra! hbad
    have hmpos := (ceiling_pos fine.npos T d L k Y).trans hbad
    have hδ (j : I) : 0 < δ j := by
      by_contra! hno
      have hzero : ∏ i, δ i = 0 := prod_eq_zero (mem_univ j) (le_antisymm hno (hOk.2 j).1)
      rw [merit,hzero,zero_pow fine.npos.ne',zero_mul] at hmpos
      exact lt_irrefl _ hmpos
    have hsmall : (∏ j, δ j)^n ≤ 1 := pow_le_one₀
      (prod_nonneg fun j _ => (hOk.2 j).1)
      (prod_le_one₀ (fun j _ => (hOk.2 j).1) (fun j _ => (hOk.2 j).2))
    have hmr : merit n (seed T χ d) ν (power T d n) δ X ≤
        rows n (matrix T χ d δ) ν (power T d n) X :=
      mul_le_of_le_one_left (rows_nn _ _ _ _ _) hsmall
    apply deny χ X Y ν δ
    refine ⟨fine,hg.Xne,hOk.1,fun j => ⟨hδ j,(hOk.2 j).2⟩,
      hmpos.trans_le hmr,?_,hpeak,?_,?_⟩
    · apply le_trans _ (hbad.le.trans hmr)
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (column_cost fine hg)) (Nat.cast_nonneg _)
    · intro j S hS hs ν' hsupp
      apply reprice hδ
      by_cases he : S = Y j
      · subst S
        have hy : 0 < ((Y j).card:ℝ) := by exact_mod_cast card_pos.mpr hs
        rw [div_self hy.ne',Real.one_rpow,one_mul]
        rw [Function.update_eq_self] at hsupp
        exact hpeak ν' δ ⟨hsupp,hOk.2⟩
      have hlt : S ⊂ Y j := Finset.ssubset_iff_subset_ne.mpr ⟨hS,he⟩
      have hsub (i : I) : Function.update Y j S i ⊆ Y i := by
        by_cases hi : i = j
        · subst i; rw [Function.update_self]; exact hS
        · rw [Function.update_of_ne hi]
      have hn := hg.columns hsub (fun i => (hsupp i).nonempty)
      have hu := ih _ ((height_replace k Y j hlt).trans_eq hm) _ _ _ rfl hn ν' δ ⟨hsupp,hOk.2⟩
      rw [ceiling_replace T d n L k Y j hs (hg.Yne j)] at hu
      exact hu.trans (mul_le_mul_of_nonneg_left hbad.le (Real.rpow_nonneg (by positivity) _))
    · intro v hv c ν' hsupp
      by_cases hne : (near χ c v X).Nonempty
      · apply reprice hδ
        have hk := (hg.rows c).order hg.Xne
        have hne' := fun j => (hsupp j).nonempty
        have hn := hg.neighborhood sym hv hne hne'
        have hu := ih _ ((height_cut T χ Y v c hk).trans_eq hm) _ _ _ rfl hn ν' δ
          ⟨hsupp,hOk.2⟩
        exact hu.trans ((ceiling_cut fine L k Y χ v c hk hne').trans
          (mul_le_mul_of_nonneg_left hbad.le (Real.exp_pos _).le))
      · rw [not_nonempty_iff_eq_empty.mp hne,rows,sum_empty]
        exact mul_nonneg (Real.exp_pos _).le (rows_nn _ _ _ _ _)

end Page
