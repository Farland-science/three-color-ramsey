module

public import AffChecker
public import AffLower

@[expose] public section

/-! Exhaustiveness of the dyadic subdivision. Both sides of a split
include their common boundary. The discarded quadrant condition is
strict, so the diagonal is always covered. -/
open Real
noncomputable section
namespace Page.Affine.Box

def coord (x d : ℤ) (a : ℝ) : ℝ := (d:ℝ)*(a/512)-x

theorem loc_coord {d : ℤ} (hd : 0 < d) (x : ℤ) (a : ℝ) :
    loc (512*x) d (coord x d a) = a := by
  have h : (0:ℝ) < d := by exact_mod_cast hd
  rw [loc,coord,Int.cast_mul,Int.cast_ofNat]
  field_simp
  ring

theorem no_skip {x y d : ℤ} {a t : ℝ} (hd : 0 < d) (hat : a ≤ t)
    (hx : |coord x d a| ≤ 1) (hy : |coord y d t| ≤ 1) :
    ¬ y+2 < x := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have h := mul_le_mul_of_nonneg_left hat hd'.le
  unfold coord at hx hy
  have h' : (x:ℝ) ≤ y+2 := by linarith only [h,(abs_le.mp hx).1,(abs_le.mp hy).2]
  exact not_lt.mpr (by exact_mod_cast h')

theorem subdivide {x d : ℤ} {a : ℝ} (h : |coord x d a| ≤ 1) :
    |coord (2*x-1) (2*d) a| ≤ 1 ∨ |coord (2*x+1) (2*d) a| ≤ 1 := by
  have hv := abs_le.mp h
  rcases le_total (coord x d a) 0 with hs | hs
  · left
    rw [abs_le]
    unfold coord at hv hs ⊢
    push_cast
    constructor <;> linarith only [hv.1,hs]
  right
  rw [abs_le]
  unfold coord at hv hs ⊢
  push_cast
  constructor <;> linarith only [hv.2,hs]

theorem exhaustive {leaf : Leaf} {P : ℝ → ℝ → Prop}
    (ok : ∀ x y d : ℤ, 0 < d → leaf x y d = true →
      ∀ a t : ℝ, a ≤ t → |coord x d a| ≤ 1 → |coord y d t| ≤ 1 → P a t)
    {x y d : ℤ} (h : Verified leaf x y d) (hd : 0 < d)
    (a t : ℝ) (hat : a ≤ t) (hx : |coord x d a| ≤ 1) (hy : |coord y d t| ≤ 1) : P a t := by
  obtain ⟨T,hT⟩ := h
  induction T generalizing x y d with
  | box i j r =>
    change (decide (i=x ∧ j=y ∧ r=d) && leaf i j r) = true at hT
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true _ _ |>.mp hT
    obtain ⟨rfl,rfl,rfl⟩ := of_decide_eq_true h₁
    exact ok _ _ _ hd h₂ a t hat hx hy
  | split A B C D ha hb hc he =>
    change ((run leaf A (2*x-1) (2*y-1) (2*d) && run leaf B (2*x-1) (2*y+1) (2*d)) &&
      (run leaf C (2*x+1) (2*y-1) (2*d) && run leaf D (2*x+1) (2*y+1) (2*d))) = true at hT
    simp only [Bool.and_eq_true] at hT
    have hd' : 0 < 2*d := by positivity
    rcases subdivide hx with hl | hr <;> rcases subdivide hy with hl' | hr'
    · exact ha hd' hl hl' hT.1.1
    · exact hb hd' hl hr' hT.1.2
    · exact hc hd' hr hl' hT.2.1
    · exact he hd' hr hr' hT.2.2

theorem full_triangle {leaf : Leaf} {P : ℝ → ℝ → Prop}
    (ok : ∀ x y d : ℤ, 0 < d → leaf x y d = true →
      ∀ a t : ℝ, a ≤ t → |coord x d a| ≤ 1 → |coord y d t| ≤ 1 → P a t)
    (h : Verified leaf 0 0 1) (a t : ℝ)
    (ha : -512 ≤ a) (hat : a ≤ t) (ht : t ≤ 512) : P a t := by
  apply exhaustive ok h (by norm_num) a t hat
  · norm_num [coord,abs_le]
    constructor <;> linarith only [ha,hat,ht]
  · norm_num [coord,abs_le]
    constructor <;> linarith only [ha,hat,ht]

end Page.Affine.Box
