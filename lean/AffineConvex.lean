module

public import AffineTop
public import Mathlib.Analysis.Convex.Combination

@[expose] public section

/-!
# Extending the triple price over a patch

Adapted from the triangle argument in LowConvex. The control, including the
direct prices, stays fixed. The strict sublevel set is convex, so a common
edge needs no agreement between the controls on its two sides.
-/

open Finset Real
noncomputable section
namespace Page.Affine

private def l11Domain : Set Rates := {p | ∀ i, 24/100 < p i}

private theorem l11_domain_convex : Convex ℝ l11Domain := by
  intro p hp q hq a b ha hb hab i
  exact (convex_Ioi (𝕜 := ℝ) (24/100 : ℝ)) (hp i) (hq i) ha hb hab

private theorem l11_ordered {p : Rates} (hp : OrderedRegion p) : p ∈ l11Domain := by
  obtain ⟨_, h₂₁, h₁₀, lo, _⟩ := hp
  have h₂ : 24/100 < p 2 := lt_of_le_of_lt (by norm_num) lo
  have h₁ := h₂.trans_le h₂₁
  intro i
  fin_cases i
  · exact h₁.trans_le h₁₀
  · exact h₁
  · exact h₂

private theorem l11_entropy (shape : Page.AffineEntropyClaim) (i : Col)
    (z : ℝ) (lo : -(300/1000) ≤ z) (hi : z ≤ 1) :
    ConvexOn ℝ l11Domain (fun p => entropy (p i) z) := by
  refine ⟨l11_domain_convex, ?_⟩
  intro p hp q hq a b ha hb hab
  exact (shape z lo hi).2.2 (hp i) (hq i) ha hb hab

private theorem l11_log (i : Col) : ConcaveOn ℝ l11Domain (fun p => log (p i)) := by
  refine ⟨l11_domain_convex, ?_⟩
  intro p hp q hq a b ha hb hab
  have pos : (0 : ℝ) < 24/100 := by norm_num
  exact strictConcaveOn_log_Ioi.concaveOn.2 (pos.trans (hp i)) (pos.trans (hq i)) ha hb hab

private theorem l11_exp {f : Rates → ℝ} (hf : ConvexOn ℝ l11Domain f) :
    ConvexOn ℝ l11Domain (fun p => exp (f p)) := by
  refine ⟨hf.1, ?_⟩
  intro p hp q hq a b ha hb hab
  exact (exp_le_exp.mpr (hf.2 hp hq ha hb hab)).trans
    (convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab)

private theorem l11_sum {s : Finset Col} {f : Rates → Col → ℝ}
    (hf : ∀ i, ConvexOn ℝ l11Domain (fun p => f p i)) :
    ConvexOn ℝ l11Domain (fun p => ∑ i ∈ s, f p i) := by
  refine ⟨l11_domain_convex, ?_⟩
  intro p hp q hq a b ha hb hab
  rw [smul_sum, smul_sum, ← sum_add_distrib]
  exact sum_le_sum (fun i _ => (hf i).2 hp hq ha hb hab)

/-- Combine the exponents in the mixed term before invoking convexity. -/
private theorem l11_extra {f g : Rates → ℝ} {c d : ℝ}
    (hf : ConvexOn ℝ l11Domain f) (hg : ConvexOn ℝ l11Domain g)
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    ConvexOn ℝ l11Domain (fun p => exp (f p) * (c + d * exp (g p))) := by
  refine (((l11_exp hf).smul hc).add ((l11_exp (hf.add hg)).smul hd)).congr ?_
  intro p _
  change c * exp (f p) + d * exp (f p + g p) = exp (f p) * (c + d * exp (g p))
  rw [Real.exp_add]
  ring

private theorem l11_fee (shape : Page.AffineEntropyClaim) (b : Raw 3)
    (ht : ∀ i, 0 < b.t i) :
    ConvexOn ℝ l11Domain (fun p => fee3 b p + allowance) := by
  have others (i : Col) (z : ℝ) (lo : -(300/1000) ≤ z) (hi : z ≤ 1) :
      ConvexOn ℝ l11Domain (fun p => ∑ j ∈ univ.erase i, b.t j * entropy (p j) z) := by
    apply l11_sum
    intro j
    exact (l11_entropy shape j z lo hi).smul (ht j).le
  unfold fee3
  apply ConvexOn.add_const
  apply l11_sum
  intro i
  have charge := (concaveOn_const (b.a i) l11_domain_convex).add ((l11_log i).smul (ht i).le)
  have active := l11_exp (((convexOn_const
    (0.292 * 0.075 + (1 - 0.292) * shift i) l11_domain_convex).add
    (others i 0.292 (by norm_num) (by norm_num))).sub charge)
  have first := (convexOn_const (-0.300 * shift i) l11_domain_convex).add
    ((l11_entropy shape i (-0.300) (by norm_num) (by norm_num)).smul (ht i).le)
  have second := (convexOn_const (0.785 * (0.075 - shift i)) l11_domain_convex).add
    (others i 0.785 (by norm_num) (by norm_num))
  exact active.add (l11_extra first second (by norm_num) (by norm_num))

private theorem l11_patch_mem {S : Set Rates} (hS : Convex ℝ S) {P : Patch} {p : Rates}
    (hp : Contains P p) (hv : ∀ j, toRates (P.verts j) ∈ S) : p ∈ S := by
  obtain ⟨a, b, c, ha, hb, hc, habc, h⟩ := hp
  let w : Col → ℝ := ![a, b, c]
  have hmix : ∑ i, w i • toRates (P.verts i) = p := by
    rw [Fin.sum_univ_three]
    funext j
    exact (h j).symm
  rw [← hmix]
  apply hS.sum_mem
  · intro i _
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  · rw [Fin.sum_univ_three]
    exact habc
  · exact fun i _ => hv i

/-- Some vertex is at least as expensive as the given point. Thus interpolation
preserves any common margin at the vertices, including a non-strict bound. -/
private theorem l11_vertex_bound {f : Rates → ℝ} (hf : ConvexOn ℝ l11Domain f)
    {P : Patch} {p : Rates} (hp : Contains P p)
    (order : ∀ j, OrderedRegion (toRates (P.verts j))) :
    ∃ j, f p ≤ f (toRates (P.verts j)) := by
  by_contra h
  have bad := l11_patch_mem (hf.convex_lt (f p)) hp (fun j =>
    ⟨l11_ordered (order j), lt_of_not_ge (fun hj => h ⟨j, hj⟩)⟩)
  exact (lt_irrefl (f p)) bad.2

/-- At every ordered degree vector the control of a containing patch works. -/
theorem extend (s : Data) (shape : Page.AffineEntropyClaim) (mix : MixClaim)
    (price : PriceCertificate s) (cover : PatchClaim) : Extension := by
  intro p hp
  obtain ⟨i, hi⟩ := cover.1 p hp
  have ht := (mix _ _ _ _ le_rfl (price.mixtures i)).2.1
  obtain ⟨j, hj⟩ := l11_vertex_bound (l11_fee shape (patches i).ctrl ht) hi (cover.2 i)
  exact ⟨i, hj.trans_lt (price.fees i j)⟩

end Page.Affine
