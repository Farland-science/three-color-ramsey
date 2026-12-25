module

public import PagePayments

@[expose] public section

/-! The vertex at the pivot is not in its own color neighborhood. Its
individual contribution is covered by the original column size bounds. -/
open Finset Real Profile
noncomputable section
namespace Page
open scoped Classical
namespace World
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    (P : World I V)

private theorem entry_upper (nu : I → Law V) (i : V) (j : I) :
    max 0 (entry P.M nu P.h i j) ≤ norm (nu j) (P.h j) := by
  apply max_le (norm_pos _ _).le
  apply sum_le_sum
  intro y _
  apply mul_le_of_le_one_right (Real.rpow_nonneg ((nu j).nonneg y) _)
  change P.bits j i y - P.p j - P.δ j ≤ 1
  have hp : 0 < P.p j := P.cert.toRoom.Ppos j
  exact ((sub_le_self _ (P.cert.sh j).1.le).trans (sub_le_self _ hp.le)).trans (bit_le _ _ _ _)

private theorem row_upper (bound : NormClaim) (nu : I → Law V)
    (hs : ∀ j, Supported (nu j) (P.Y j)) (i : V) :
    row P.n P.M nu P.h i ≤ Real.exp (dot P.J (fun j => size (P.Y j))) := by
  rw [dot,Real.exp_sum]
  apply Finset.prod_le_prod₀
  · exact fun _ _ => pow_nonneg (le_max_left _ _) _
  intro j _
  have hne := (hs j).nonempty
  have hp : 0 < ((P.Y j).card:ℝ) := by exact_mod_cast card_pos.mpr hne
  have hn : (P.n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr P.cert.npos.ne'
  have hu := bound (nu j) (P.Y j) (P.h j) hne (hs j) (P.cert.hpos j) (P.cert.hle j)
  apply (pow_le_pow_left₀ (le_max_left _ _) ((P.entry_upper nu i j).trans hu) P.n).trans
  apply le_of_eq
  rw [Real.rpow_def_of_pos hp,← Real.exp_natCast_mul]
  have he : 1-P.h j = P.J j/P.n := by
    change 1-(1-P.J j/P.n) = _
    ring
  rw [he,size]
  congr 1
  field_simp

theorem diagonal_bound (bound : NormClaim) (v : V) (nu : I → Law V)
    (hs : ∀ j, Supported (nu j) (P.Y j)) :
    rows P.n P.M nu P.h {v} ≤ P.d * P.S := by
  rw [rows,sum_singleton]
  apply (P.row_upper bound nu hs v).trans
  have hd := (div_le_iff₀ (Nat.cast_pos.mpr P.cert.npos : (0:ℝ) < P.n)).mp P.cert.diag
  have hc : (P.n:ℝ)*Real.exp (dot P.J (fun j => size (P.Y j))) ≤ P.S := P.cert.major
  exact (le_mul_of_one_le_left (Real.exp_pos _).le hd).trans
    ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left hc P.cert.pos.le))

theorem diagonal_payment (inp : Inputs) {v : V} (hv : P.Good v) (c : Col) :
    P.μ.w v * P.respon (P.tilt v (P.T.z c)) v ≤ P.d * testPrice P.T P.d c := by
  have hu := inp.transfer P.n P.M P.h P.X {v} P.Y P.μ P.ν (P.tilt v (P.T.z c)) _
    P.cert.npos P.cert.hpos P.Spos P.distrib (P.regular_tilt hv c)
    (fun j y hy => Or.inl (P.cert.supp j y hy)) (P.diagonal_bound inp.normBound v)
  rw [sum_singleton] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left (P.color_payment hv c) P.cert.pos.le)

theorem color_bound (inp : Inputs) {v : V} (hv : P.Good v) (c : Col) :
    (∑ i ∈ P.F with P.χ v i = c, P.μ.w i * P.respon (P.tilt v (P.T.z c)) i) ≤
      (Real.exp (-P.T.a c) + P.d) * testPrice P.T P.d c := by
  have hsub : (P.F.filter fun i => P.χ v i = c) ⊆ insert v (near P.χ c v P.X) := by
    intro i hi
    obtain ⟨hi,hc⟩ := mem_filter.mp hi
    rcases eq_or_ne i v with he|hne
    · exact mem_insert.mpr (Or.inl he)
    exact mem_insert_of_mem (mem_filter.mpr ⟨P.live_mem ((P.memF.mp hi).1),hne.symm,hc⟩)
  have hno : v ∉ near P.χ c v P.X := fun h => (mem_filter.mp h).2.1 rfl
  apply (sum_le_sum_of_subset_of_nonneg hsub
    (fun i _ _ => mul_nonneg (P.μ.nonneg i) (P.response_nn _ i))).trans
  rw [sum_insert hno,add_mul,add_comm (P.μ.w v * _)]
  exact add_le_add (P.pivot_payment inp.transfer hv c) (P.diagonal_payment inp hv c)

end World
end Page
