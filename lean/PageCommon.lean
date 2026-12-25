module

public import PageAverage

@[expose] public section

/-! Uniform column weights and a fixed shift yield the claimed logarithmic
comparison. The degree margin and additive constant are selected before
the ambient vertex type, the offsets and all target orders. -/
open Finset Real Profile
noncomputable section
namespace Page
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    {T : Config I} {χ : V → V → Col} {L : I → ℝ} {k : Orders}
    {X : Finset V} {Y : I → Finset V} {d τ : ℝ} {n : ℕ}

def uniform (Z : Finset V) (hz : Z.Nonempty) : Law V where
  w y := if y ∈ Z then 1/(Z.card:ℝ) else 0
  nonneg y := by split <;> positivity
  total := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    have hp : (Z.card:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr hz).ne'
    exact mul_div_cancel₀ _ hp

def seedShift (I : Type) (d : ℝ) (_ : I) : ℝ := d/4

def pref (I : Type) [Fintype I] (d : ℝ) (n : ℕ) : ℝ :=
  (∏ j : I, seedShift I d j)^n

omit [DecidableEq I] in
theorem pref_pos (h : 0 < d) (I : Type) [Fintype I] (n : ℕ) : 0 < pref I d n :=
  pow_pos (prod_pos (fun _ _ => div_pos h (by norm_num))) _

omit [Fintype V] [DecidableEq V] in
private theorem bit_sum (χ : V → V → Col) (Z : Finset V) (v : V) (c : Col) :
    (∑ y ∈ Z, bit χ c v y) = (near χ c v Z).card := by
  simp only [bit,← sum_filter,sum_const,nsmul_eq_mul,mul_one,near]

omit [Fintype I] [DecidableEq I] in
private theorem uniform_entry (hY : ∀ j, (Y j).Nonempty) (j : I) (i : V) {a : I → ℝ}
    (hp : 0 < a j) :
    entry (matrix T χ d (seedShift I d)) (fun j => uniform (Y j) (hY j)) a i j =
      (1/((Y j).card:ℝ)) ^ (a j) *
        ((near χ (T.col j) i (Y j)).card -
          (Y j).card * shiftedP T d j - (Y j).card * (d/4)) := by
  rw [entry,← sum_subset (subset_univ (Y j)) (by
    intro y _ hy
    simp only [uniform,ite_eq_right hy,Real.zero_rpow hp.ne',zero_mul])]
  have he :
      (∑ y ∈ Y j, (uniform (Y j) (hY j)).w y ^ a j *
          matrix T χ d (seedShift I d) j i y) =
      (1/((Y j).card:ℝ)) ^ (a j) *
        ∑ y ∈ Y j, (bit χ (T.col j) i y - shiftedP T d j - d/4) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro y hy
    simp only [uniform,ite_eq_left hy,matrix,kernel,seed,seedShift]
  rw [he,sum_sub_distrib,sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,bit_sum]

private theorem dense_entry (fine : Fine T d τ n) (hY : ∀ j, (Y j).Nonempty)
    (j : I) (i : V) (hi : i ∈ X)
    (hd : Dense χ (T.col j) (T.p j-d/2) X (Y j)) :
    (seedShift I d j)^n * Real.exp (shiftedT T d j * size (Y j)) ≤
      (max 0 (entry (matrix T χ d (seedShift I d))
        (fun j => uniform (Y j) (hY j)) (power T d n) i j))^n := by
  have hc : 0 < ((Y j).card:ℝ) := by exact_mod_cast card_pos.mpr (hY j)
  have hn : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr fine.npos.ne'
  have he : (1/((Y j).card:ℝ))^(power T d n j) * (Y j).card =
      Real.exp ((shiftedT T d j / n) * size (Y j)) := by
    rw [Real.rpow_def_of_pos (one_div_pos.mpr hc),Real.log_div one_ne_zero hc.ne',
      Real.log_one,zero_sub]
    calc
      _ = Real.exp (-size (Y j) * power T d n j) * Real.exp (size (Y j)) :=
        congrArg _ (Real.exp_log hc).symm
      _ = _ := by
        rw [← Real.exp_add,power,H]
        congr 1
        ring
  have hx :
      seedShift I d j * Real.exp ((shiftedT T d j / n)*size (Y j)) ≤
        entry (matrix T χ d (seedShift I d))
          (fun j => uniform (Y j) (hY j)) (power T d n) i j := by
    rw [← he,uniform_entry hY _ _ (fine.hpos j),mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by positivity) _)
    unfold seedShift shiftedP
    linarith only [hd i hi]
  have hz : 0 ≤ seedShift I d j := div_nonneg fine.pos.le (by norm_num)
  apply le_trans _ (pow_le_pow_left₀ (mul_nonneg hz (Real.exp_pos _).le)
    (hx.trans (le_max_right _ _)) n)
  rw [mul_pow,← Real.exp_natCast_mul]
  have hmul : (n:ℝ) * (shiftedT T d j / n * size (Y j)) = shiftedT T d j * size (Y j) := by
    field_simp
  rw [hmul]

private theorem dense_rows (fine : Fine T d τ n) (hY : ∀ j, (Y j).Nonempty)
    (hd : ∀ j, Dense χ (T.col j) (T.p j-d/2) X (Y j)) :
    (X.card:ℝ) * (pref I d n * Real.exp (dot (shiftedT T d) (fun j => size (Y j)))) ≤
    rows n (matrix T χ d (seedShift I d)) (fun j => uniform (Y j) (hY j)) (power T d n) X := by
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i hi
  rw [pref,dot,Real.exp_sum,← prod_pow,← prod_mul_distrib]
  exact prod_le_prod₀ (fun _ _ => mul_nonneg (pow_nonneg (div_nonneg fine.pos.le (by norm_num)) n)
    (Real.exp_pos _).le) (fun j _ => dense_entry fine hY j i hi (hd j))

private theorem finish_dense (fine : Fine T d τ n) (good : Allowed T.toTest χ L k X Y)
    (hb : Bounded T χ L d n k X Y)
    (hd : ∀ j, Dense χ (T.col j) (T.p j-d/2) X (Y j)) :
    size X + ∑ j, T.t j * size (Y j) ≤
      charge T.a k + dot T.t L + (Real.log n - 2*Real.log (pref I d n)) := by
  have hu := hb (fun j => uniform (Y j) (good.Yne j)) (seedShift I d) ⟨by
    intro j y hy
    exact ite_eq_right hy, fun j => by unfold seedShift; constructor <;> linarith only [fine.pos,fine.small]⟩
  have hp := pref_pos fine.pos I n
  have hx : 0 < (X.card:ℝ) := by exact_mod_cast card_pos.mpr good.Xne
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr fine.npos
  have hi := (mul_le_mul_of_nonneg_left (dense_rows fine good.Yne hd) hp.le).trans hu
  have hh := Real.log_le_log (mul_pos hp (mul_pos hx (mul_pos hp (Real.exp_pos _)))) hi
  rw [ceiling,Real.log_mul hp.ne' (by positivity),Real.log_mul hx.ne' (by positivity),
    Real.log_mul hp.ne' (Real.exp_pos _).ne',Real.log_exp,Real.log_mul hn.ne' (Real.exp_pos _).ne',
    Real.log_exp] at hh
  have hm : dot (shiftedT T d) (fun j => size (Y j)) =
      (∑ j, T.t j * size (Y j)) + d*volume Y := by
    simp only [dot,shiftedT,add_mul,sum_add_distrib,volume,mul_sum]
  rw [hm] at hh
  unfold size at hh ⊢
  linarith only [hh]

theorem common (inp : Inputs) : Common := by
  intro I _ _ T buf amp cap ha
  obtain ⟨d,τ,n,hf⟩ := fine_exists inp (T:=⟨T,buf,amp,cap⟩) ha
  refine ⟨d/2,half_pos hf.pos,Real.log n - 2*Real.log (pref I d n),?_⟩
  intro V _ _ χ L k X Y sym good hd
  exact finish_dense hf good (bounded inp hf (exclude inp ⟨T,buf,amp,cap⟩ d τ n) sym good) hd

end Page
