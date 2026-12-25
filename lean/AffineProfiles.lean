module

public import AffineStatement
public import AffineClosing
public import AffineFiniteCover
public import AffineBook
public import AffineLinear

@[expose] public section

/-! Keep four asymmetric forms in addition to the symmetric form. -/
open Finset Real
noncomputable section
namespace Page.Affine

private def highlighted : Fin 5 → ℕ := ![0,173,264,1369,1410]

private theorem check_highlighted :
    ∀ i : Fin 5, highlighted i < 1414 ∧
      ∀ c : Col, data (highlighted i) c = pricesOfOrders i c := by
  decide +kernel

theorem five_from_windows (works : ∀ i < 1414, Works data 1414 i) : FivePlaneClaim := by
  obtain ⟨C,hC⟩ := close_uniform cover (by decide : 0 < 1414) positive works
  refine ⟨C,?_⟩
  intro i σ k N hN hlarge χ hs
  by_contra bad
  have hav : Avoids χ k univ := by
    intro c S _ hmono
    by_contra! hle
    obtain ⟨Z,hZ,hcard⟩ := exists_subset_card_eq hle
    exact bad ⟨c,Z,hcard,fun a ha b hb hne => hmono a (hZ ha) b (hZ hb) hne⟩
  let u : Rates := fun c => (pricesOfOrders i (σ c):ℝ)/10^14
  have hm : InBook (realBook data) 1414 u := by
    refine ⟨highlighted i, (check_highlighted i).1, σ, fun c => ?_⟩
    rw [realBook, val, (check_highlighted i).2]
  have hsz := hC (Fin N) χ univ k hs (card_pos.mp (by simpa using hN)) hav u hm
  rw [size,card_univ,Fintype.card_fin] at hsz
  exact hlarge.not_ge hsz

end Page.Affine
