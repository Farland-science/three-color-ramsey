module

public import AffineTop

@[expose] public section

/-! Package the three color tests and six common tilts. Each pair of
common tilts corresponds to one distinguished coordinate. -/
open Finset Real
noncomputable section
namespace Page.Affine
open scoped Classical

def spread (i : Col) (a z : ℝ) : Rates := fun j => if j=i then a else z

def coefficient (i : Col) :=
  Real.exp (0.292*0.075+(1-0.292)*shift i)

structure Aux where
  e : ℝ
  w : Rates

def lowAux (i : Col) : Aux :=
  ⟨(0.0000395:ℝ) * Real.exp (-0.300*shift i), spread i (-0.300) 0⟩

def highAux (i : Col) : Aux :=
  ⟨(0.0000005:ℝ) * Real.exp (-0.300*shift i+0.785*(0.075-shift i)), spread i (-0.300) 0.785⟩

def bundle : Fin 6 → Aux :=
  ![lowAux 0,highAux 0,lowAux 1,highAux 1,lowAux 2,highAux 2]

theorem bundle_sum (f : Aux → ℝ) :
    (∑ k, f (bundle k)) = ∑ i, (f (lowAux i)+f (highAux i)) := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
    Fin.sum_univ_three,Fin.sum_univ_three]
  change f (lowAux 0)+(f (highAux 0)+(f (lowAux 1)+
    (f (highAux 1)+f (lowAux 2)+f (highAux 2)))) = _
  ring

theorem bundle_all (f : Aux → Prop)
    (l : ∀ i, f (lowAux i)) (h : ∀ i, f (highAux i)) :
    ∀ k, f (bundle k) := by
  intro k
  fin_cases k
  · exact l 0
  · exact h 0
  · exact l 1
  · exact h 1
  · exact l 2
  · exact h 2

def triTest (b : Raw 3) (p : Rates) : Test Col where
  col := id
  t := b.t
  p := p
  A := fun i => b.a i / b.t i
  a := b.a
  b := coefficient
  z := fun i => spread i 1 (0.292)
  e := fun k => (bundle k).e
  w := fun k => (bundle k).w
  C := qConst
  Q := fun x => Q (x 0) (x 1) (x 2)

theorem spread_dot (x : Rates) (i : Col) (a z : ℝ) :
    dot (spread i a z) x = a*x i+z*((∑ j, x j)-x i) := by
  have hs : (∑ j, x j) - x i = ∑ j ∈ univ.erase i, x j := by
    rw [← sum_erase_add univ x (mem_univ i),add_sub_cancel_right]
  rw [hs,dot,← sum_erase_add _ _ (mem_univ i),spread,ite_eq_left rfl,mul_sum,add_comm]
  apply congrArg ((a*x i) + ·)
  apply sum_congr rfl
  intro j hj
  rw [spread,ite_eq_right (mem_erase.mp hj).1]

theorem spread_cost (x p : Rates) (i : Col) (a z : ℝ) :
    cost x p (spread i a z) =
      x i * entropy (p i) a + ∑ j ∈ univ.erase i, x j * entropy (p j) z := by
  rw [cost,← sum_erase_add _ _ (mem_univ i),spread,ite_eq_left rfl,add_comm]
  apply congrArg ((x i * entropy (p i) a) + ·)
  apply sum_congr rfl
  intro j hj
  rw [spread,ite_eq_right (mem_erase.mp hj).1]

theorem triple_entropy_zero (p : ℝ) : entropy p 0 = 0 := by simp [entropy]

theorem triple_entropy_one (p : ℝ) : entropy p 1 = -Real.log p := by simp [entropy]

def averageShift (x : Rates) (i : Col) := x i + shift i

theorem shift_sum (x : Rates) :
    ∑ j, averageShift x j = (∑ j, x j) + 0.075 := by
  simp only [averageShift,sum_add_distrib,shift,sum_ite_eq',mem_univ,ite_true]

def mainValue (x : Rates) (c : Col) :=
  Real.exp (averageShift x c + 0.292 *
    ((∑ j, averageShift x j)-averageShift x c))

def commonValue (x : Rates) (i : Col) :=
  (0.0000395:ℝ) * Real.exp (-0.300*averageShift x i) +
  (0.0000005:ℝ) * Real.exp (-0.300*averageShift x i +
    0.785*((∑ j, averageShift x j)-averageShift x i))

theorem main_eq (x : Rates) (i : Col) :
    coefficient i * Real.exp (dot (spread i 1 (0.292)) x) = mainValue x i := by
  rw [coefficient,spread_dot,← Real.exp_add,mainValue,shift_sum,averageShift]
  congr 1
  ring

theorem extra_eq (x : Rates) (i : Col) :
    (lowAux i).e * Real.exp (dot (lowAux i).w x) +
      (highAux i).e * Real.exp (dot (highAux i).w x) = commonValue x i := by
  rw [commonValue,shift_sum]
  simp only [lowAux,highAux,spread_dot,averageShift,
    mul_assoc,← Real.exp_add]
  apply congrArg₂ (· + ·)
  · apply congrArg ((0.0000395:ℝ) * ·); apply congrArg Real.exp; ring
  · apply congrArg ((0.0000005:ℝ) * ·); apply congrArg Real.exp; ring

theorem paid_extra (x : Rates) :
    (∑ k, (bundle k).e * Real.exp (dot (bundle k).w x)) = ∑ i, commonValue x i := by
  rw [bundle_sum (fun u => u.e * Real.exp (dot u.w x))]
  exact sum_congr rfl (fun i _ => extra_eq x i)

theorem average_shift_eq (x : Rates) : averageShift x = shifted x := by
  funext i
  fin_cases i <;> norm_num [averageShift,shift,shifted]

end Page.Affine
