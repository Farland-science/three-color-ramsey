module

public import PageRegular

@[expose] public section

/-! The row-response ratio is exactly a perturbation of the Gram entry,
up to a positive factor close to one on the retained rows. -/
open Finset Real Profile Filter
noncomputable section
namespace Page
open scoped Classical
namespace World
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    (P : World I V)

def centered (j : I) (i y : V) := P.bits j i y / P.degree i j - 1

def coeff (j : I) (y : V) := P.n * P.r₀ j * (P.ξ j).w y

def gram (v i : V) (j : I) :=
  ∑ y, P.coeff j y * P.centered j v y * P.centered j i y

def tilt (v : V) (z : I → ℝ) (j : I) (y : V) := 1 + z j * P.centered j v y

theorem coeff_nn (j : I) (y : V) : 0 ≤ P.coeff j y :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (P.r₀pos j).le) ((P.ξ j).nonneg y)

private theorem center_mean {v : V} (hv : 0 < P.μ.w v) (j : I) :
    (P.ξ j).E (P.centered j v) = 0 := by
  unfold centered
  rw [Law.sub, Law.div,Law.const]
  change P.degree v j / P.degree v j - 1 = 0
  rw [div_self (P.degree_pos hv j).ne',sub_self]

private theorem q_center {i : V} (hi : 0 < P.μ.w i) (j : I) (y : V) :
    P.q i j y = (P.ξ j).w y * (1+(P.degree i j/P.gap i j)*P.centered j i y) := by
  change ((P.ν j).w y ^ P.h j * P.M j i y)/P.E i j = _
  rw [P.E_eq]
  have hd := (P.degree_pos hi j).ne'
  have hg := (P.gap_pos hi j).ne'
  have hn := (norm_pos (P.ν j) (P.h j)).ne'
  change ((P.ν j).w y ^ P.h j * (P.bits j i y-P.p j-P.δ j)) /
      (norm (P.ν j) (P.h j) * P.gap i j) =
    ((P.ν j).w y ^ P.h j /norm (P.ν j) (P.h j)) *
      (1+(P.degree i j/P.gap i j)*(P.bits j i y/P.degree i j-1))
  field_simp
  unfold gap
  ring

theorem tilted_dot {v i : V} (hv : 0 < P.μ.w v) (hi : 0 < P.μ.w i)
    (z : I → ℝ) (j : I) :
    dot (P.q i j) (P.tilt v z j) =
      1+z j*P.ratio i j*P.gram v i j/P.n := by
  have he (y : V) : P.q i j y * P.tilt v z j y =
      P.q i j y + z j * ((P.ξ j).w y * P.centered j v y) +
      (z j * P.ratio i j / P.n) * (P.coeff j y * P.centered j v y * P.centered j i y) := by
    have hn : (P.n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr P.cert.npos.ne'
    have hr := (P.r₀pos j).ne'
    rw [P.q_center hi,tilt,coeff,ratio]
    have hg := (P.gap_pos hi j).ne'
    field_simp
    ring
  rw [dot]
  simp only [he, sum_add_distrib,← mul_sum, P.q_total hi j]
  have hc : ∑ y, (P.ξ j).w y * P.centered j v y = 0 := P.center_mean hv j
  rw [hc,mul_zero,add_zero,gram]
  ring

theorem response_tent {v i : V} (hv : P.Good v) (hi : P.Good i)
    (z : I → ℝ) :
    P.respon (P.tilt v z) i = tent P.n z (P.ratio i) (P.gram v i) := by
  apply prod_congr rfl
  intro j _
  change (max 0 (dot (P.q i j) (P.tilt v z j))) ^ P.n = _
  rw [P.tilted_dot hv.1 hi.1]

theorem tilt_nn {v : V} (hv : P.Good v) (z : I → ℝ) (j : I)
    (hl : Guard (P.p j) (z j) ∨ |z j| < P.p j) (hu : z j ≤ 1) (y : V) :
    0 ≤ P.tilt v z j y := by
  have hd := P.degree_pos hv.1 j
  have hp := P.degree_gt hv.1 j
  by_cases he : IsEdge P.χ (P.T.col j) v y
  · have hb : P.bits j v y = 1 := ite_eq_left he
    rw [tilt,centered,hb,show 1+z j*(1/P.degree v j-1) = 1-z j+z j/P.degree v j by ring]
    rcases hl with (hn|⟨hp',hz⟩)|hh
    · exact (positive_ratio hd (Or.inl hn) hu).le
    · exact (positive_ratio hd (Or.inr ⟨hp'.trans hp,hz⟩) hu).le
    · by_cases hs : 0 ≤ z j
      · exact (positive_ratio hd (Or.inl hs) hu).le
      have hz := (neg_le_abs (z j)).trans (hh.le.trans hp.le)
      have hg := (le_div_iff₀ hd).mpr (show (-1:ℝ)*P.degree v j ≤ z j by linarith only [hz])
      linarith only [hg,hs]
  · have hb : P.bits j v y = 0 := ite_eq_right he
    rw [tilt,centered,hb,zero_div]
    linarith only [hu]

theorem tariff_eq (v : V) (z : I → ℝ) (j : I) :
    tariff (P.ν j) (P.h j) P.n (P.tilt v z j) =
      factorTariff (P.h j) (P.degree v j) (P.raw v j) (z j) P.n := by
  let A := (1-z j+z j / P.degree v j)^(1/P.h j)
  let B := (1-z j)^(1/P.h j)
  have he (y : V) : P.tilt v z j y ^ (1/P.h j) =
      P.bits j v y * A + (1-P.bits j v y) * B := by
    by_cases hp : IsEdge P.χ (P.T.col j) v y
    · have hb : P.bits j v y = 1 := ite_eq_left hp
      rw [tilt,centered,hb,one_mul,sub_self,zero_mul,add_zero]
      unfold A
      congr 1
      ring
    · have hb : P.bits j v y = 0 := ite_eq_right hp
      rw [tilt,centered,hb,zero_mul,zero_div,sub_zero,one_mul,zero_add]
      unfold B
      congr 1
      ring
  unfold tariff
  simp only [he,Law.add,Law.rightScale,Law.sub,Law.const]
  rfl

end World
end Page
