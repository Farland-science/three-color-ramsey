module

public import AffineProfiles
public import AffineThirdWindow
public import AffineConclusion
public import AffineMix
public import AffineTransfer
public import AffineLinearProof
public import AffineFirstData
public import AffineDiv
public import AffineFee
public import AffineBands
public import AffinePairData
public import AffinePatches
public import AffineConvex
public import AffinePrices
public import PageUniversal
public import TwinProof
public import AffGeometry
public import AffBernstein

@[expose] public section

/-! The ranges partition the compact table into one distinguished row,
1,237 single-column rows and 176 two-column rows. All refer to the full
table regardless of their indices. -/
namespace Page.Affine

theorem single_windows : ∀ i : ℕ, 1 ≤ i → i ≤ 1237 → Works data 1414 i := by
  intro i hlo hhi
  exact first_sound mix_sound linear_offer window_transfer Checked.div_sound
    data 1414 i (first_records i hlo hhi)

theorem double_windows : ∀ i : ℕ, 1238 ≤ i → i ≤ 1413 → Works data 1414 i := by
  intro i hlo hhi
  exact pair_sound mix_sound window_transfer permute_window (fee_sound Checked.div_sound)
    pair_comparison Twin.shapes entropy_shape data 1414 i (pair_records i hlo hhi)

theorem triple_window (cert : FacesClaim) : Works data 1414 0 :=
  third_sound mix_sound window_transfer permute_window standard_comparison
    ⟨geometry (bernstein cert),poly_growth,poly_positive⟩ data anchor prices
    (extend data entropy_shape mix_sound prices patch_cover)

theorem all_windows (cert : FacesClaim) : ∀ i < 1414, Works data 1414 i := by
  intro i hi
  by_cases h : i = 0
  · subst i
    exact triple_window cert
  rcases le_or_gt i 1237 with hs | hd
  · exact single_windows i (by omega) hs
  · exact double_windows i (by omega) (by omega)

theorem all_planes (cert : FacesClaim) :
    ∀ i < 1414, Plane (realBook data i) :=
  close cover (realBook data) 1414 (by decide) positive (all_windows cert)

end Page.Affine
