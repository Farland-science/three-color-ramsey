module

public import TwinCheck

@[expose] public section

/-! Real normalization of the two-coordinate polynomial data. -/
open Real
noncomputable section
namespace Page.Twin

private theorem pos_power (i : Fin 2) (n : ℕ) :
    Positive (Fin 2) (fun x => x i ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using (Positive.const (I:=Fin 2) 1 zero_le_one)
  | succ n ih =>
    simp only [pow_succ]
    exact Positive.mul ih (Positive.coord i)

private theorem pos_mono (i j : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    Positive (Fin 2) (fun x => mono (x 0) (x 1) i j a) :=
  Positive.mul (Positive.mul (Positive.const _ (div_nonneg ha (by norm_num))) (pos_power 0 i))
    (pos_power 1 j)

private theorem mono_bound {M x y : ℝ} (hM : 512 ≤ M) (hx : |x| ≤ M) (hy : |y| ≤ M)
    (i j : ℕ) (a : ℝ) (ha : 0 ≤ a) (hn : i+j ≤ 11) :
    mono x y i j a ≤ a/10^19*M^11 := by
  rw [mono,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (le_abs_self _).trans
  rw [abs_mul,abs_pow,abs_pow]
  apply (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hx i)
    (pow_le_pow_left₀ (abs_nonneg _) hy j) (by positivity)
    (pow_nonneg ((abs_nonneg _).trans hx) _)).trans
  rw [← pow_add]
  exact pow_le_pow_right₀ (by linarith only [hM]) hn

private theorem row_value0 (x y : ℝ) :
    eval row0 (x/512) (y/512) = 10^19*q0 x y := by
  simp only [eval,row0,q0,mono,Int.cast_ofNat,Int.cast_zero]
  ring

private theorem commute0 (x y : ℝ) : q0 x y = q0 y x := by
  unfold q0 mono
  ring

private theorem positive0 :
    Positive (Fin 2) (fun x => q0 (x 0) (x 1) - 85817687/10^8) := by
  simp only [q0,add_sub_cancel_left]
  repeat' first | apply Positive.add | apply pos_mono _ _ _ (by positivity)

private theorem growth0 (M x y : ℝ) (hM : 512 ≤ M) (hx : |x| ≤ M) (hy : |y| ≤ M) :
    q0 x y ≤ 100*M^11 := by
  have h₀ : 1 ≤ M^11 := one_le_pow₀ (by linarith only [hM])
  unfold q0
  linarith only [h₀,
    mono_bound hM hx hy 0 1 5174966427326023680 (by norm_num) (by norm_num),
    mono_bound hM hx hy 0 7 448627350057 (by norm_num) (by norm_num),
    mono_bound hM hx hy 1 0 5174966427326023680 (by norm_num) (by norm_num),
    mono_bound hM hx hy 1 1 5858038054519621632 (by norm_num) (by norm_num),
    mono_bound hM hx hy 1 2 885825144597275520 (by norm_num) (by norm_num),
    mono_bound hM hx hy 1 5 62013396720191 (by norm_num) (by norm_num),
    mono_bound hM hx hy 1 6 1437284651023 (by norm_num) (by norm_num),
    mono_bound hM hx hy 2 1 885825144597275520 (by norm_num) (by norm_num),
    mono_bound hM hx hy 5 1 62013396720191 (by norm_num) (by norm_num),
    mono_bound hM hx hy 6 1 1437284651023 (by norm_num) (by norm_num),
    mono_bound hM hx hy 7 0 448627350057 (by norm_num) (by norm_num)]

private theorem row_value1 (x y : ℝ) :
    eval row1 (x/512) (y/512) = 10^19*q1 x y := by
  simp only [eval,row1,q1,mono,Int.cast_ofNat,Int.cast_zero]
  ring

private theorem commute1 (x y : ℝ) : q1 x y = q1 y x := by
  unfold q1 mono
  ring

private theorem positive1 :
    Positive (Fin 2) (fun x => q1 (x 0) (x 1) - 87381000/10^8) := by
  simp only [q1,add_sub_cancel_left]
  repeat' first | apply Positive.add | apply pos_mono _ _ _ (by positivity)

private theorem growth1 (M x y : ℝ) (hM : 512 ≤ M) (hx : |x| ≤ M) (hy : |y| ≤ M) :
    q1 x y ≤ 100*M^11 := by
  have h₀ : 1 ≤ M^11 := one_le_pow₀ (by linarith only [hM])
  unfold q1
  linarith only [h₀,
    mono_bound hM hx hy 0 1 5419347949009847296 (by norm_num) (by norm_num),
    mono_bound hM hx hy 0 7 4131713934898 (by norm_num) (by norm_num),
    mono_bound hM hx hy 1 0 5419347949009847296 (by norm_num) (by norm_num),
    mono_bound hM hx hy 1 1 6458211846996155392 (by norm_num) (by norm_num),
    mono_bound hM hx hy 1 2 1144074085587103104 (by norm_num) (by norm_num),
    mono_bound hM hx hy 1 4 16262988584321728 (by norm_num) (by norm_num),
    mono_bound hM hx hy 1 5 1823629743446792 (by norm_num) (by norm_num),
    mono_bound hM hx hy 1 6 26908495550143 (by norm_num) (by norm_num),
    mono_bound hM hx hy 2 1 1144074085587103104 (by norm_num) (by norm_num),
    mono_bound hM hx hy 2 5 15084969920306 (by norm_num) (by norm_num),
    mono_bound hM hx hy 4 1 16262988584321728 (by norm_num) (by norm_num),
    mono_bound hM hx hy 5 1 1823629743446792 (by norm_num) (by norm_num),
    mono_bound hM hx hy 5 2 15084969920306 (by norm_num) (by norm_num),
    mono_bound hM hx hy 6 1 26908495550143 (by norm_num) (by norm_num),
    mono_bound hM hx hy 7 0 4131713934898 (by norm_num) (by norm_num)]

private theorem row_value2 (x y : ℝ) :
    eval row2 (x/512) (y/512) = 10^19*q2 x y := by
  simp only [eval,row2,q2,mono,Int.cast_ofNat,Int.cast_zero]
  ring

private theorem commute2 (x y : ℝ) : q2 x y = q2 y x := by
  unfold q2 mono
  ring

private theorem positive2 :
    Positive (Fin 2) (fun x => q2 (x 0) (x 1) - 83633194/10^8) := by
  simp only [q2,add_sub_cancel_left]
  repeat' first | apply Positive.add | apply pos_mono _ _ _ (by positivity)

private theorem growth2 (M x y : ℝ) (hM : 512 ≤ M) (hx : |x| ≤ M) (hy : |y| ≤ M) :
    q2 x y ≤ 100*M^11 := by
  have h₀ : 1 ≤ M^11 := one_le_pow₀ (by linarith only [hM])
  unfold q2
  linarith only [h₀,
    mono_bound hM hx hy 0 1 4859906075146973184 (by norm_num) (by norm_num),
    mono_bound hM hx hy 0 7 207549715109 (by norm_num) (by norm_num),
    mono_bound hM hx hy 1 0 4859906075146973184 (by norm_num) (by norm_num),
    mono_bound hM hx hy 1 1 5182087904636175360 (by norm_num) (by norm_num),
    mono_bound hM hx hy 1 2 690935957702443264 (by norm_num) (by norm_num),
    mono_bound hM hx hy 1 5 34714388082570 (by norm_num) (by norm_num),
    mono_bound hM hx hy 1 6 700897072934 (by norm_num) (by norm_num),
    mono_bound hM hx hy 2 1 690935957702443264 (by norm_num) (by norm_num),
    mono_bound hM hx hy 5 1 34714388082570 (by norm_num) (by norm_num),
    mono_bound hM hx hy 6 1 700897072934 (by norm_num) (by norm_num),
    mono_bound hM hx hy 7 0 207549715109 (by norm_num) (by norm_num)]

private theorem row_value3 (x y : ℝ) :
    eval row3 (x/512) (y/512) = 10^19*q3 x y := by
  simp only [eval,row3,q3,mono,Int.cast_ofNat,Int.cast_zero]
  ring

private theorem commute3 (x y : ℝ) : q3 x y = q3 y x := by
  unfold q3 mono
  ring

private theorem positive3 :
    Positive (Fin 2) (fun x => q3 (x 0) (x 1) - 87870266/10^8) := by
  simp only [q3,add_sub_cancel_left]
  repeat' first | apply Positive.add | apply pos_mono _ _ _ (by positivity)

private theorem growth3 (M x y : ℝ) (hM : 512 ≤ M) (hx : |x| ≤ M) (hy : |y| ≤ M) :
    q3 x y ≤ 100*M^11 := by
  have h₀ : 1 ≤ M^11 := one_le_pow₀ (by linarith only [hM])
  unfold q3
  linarith only [h₀,
    mono_bound hM hx hy 0 1 5499059104075666432 (by norm_num) (by norm_num),
    mono_bound hM hx hy 0 7 523776634744 (by norm_num) (by norm_num),
    mono_bound hM hx hy 1 0 5499059104075666432 (by norm_num) (by norm_num),
    mono_bound hM hx hy 1 1 6637484433642175488 (by norm_num) (by norm_num),
    mono_bound hM hx hy 1 2 1217902773504668928 (by norm_num) (by norm_num),
    mono_bound hM hx hy 1 5 152599756817516 (by norm_num) (by norm_num),
    mono_bound hM hx hy 1 6 1385779786668 (by norm_num) (by norm_num),
    mono_bound hM hx hy 2 1 1217902773504668928 (by norm_num) (by norm_num),
    mono_bound hM hx hy 2 5 1873403927651 (by norm_num) (by norm_num),
    mono_bound hM hx hy 5 1 152599756817516 (by norm_num) (by norm_num),
    mono_bound hM hx hy 5 2 1873403927651 (by norm_num) (by norm_num),
    mono_bound hM hx hy 6 1 1385779786668 (by norm_num) (by norm_num),
    mono_bound hM hx hy 7 0 523776634744 (by norm_num) (by norm_num)]

private theorem row_value4 (x y : ℝ) :
    eval row4 (x/512) (y/512) = 10^19*q4 x y := by
  simp only [eval,row4,q4,mono,Int.cast_ofNat,Int.cast_zero]
  ring

private theorem commute4 (x y : ℝ) : q4 x y = q4 y x := by
  unfold q4 mono
  ring

private theorem positive4 :
    Positive (Fin 2) (fun x => q4 (x 0) (x 1) - 85150000/10^8) := by
  simp only [q4,add_sub_cancel_left]
  repeat' first | apply Positive.add | apply pos_mono _ _ _ (by positivity)

private theorem growth4 (M x y : ℝ) (hM : 512 ≤ M) (hx : |x| ≤ M) (hy : |y| ≤ M) :
    q4 x y ≤ 100*M^11 := by
  have h₀ : 1 ≤ M^11 := one_le_pow₀ (by linarith only [hM])
  unfold q4
  linarith only [h₀,
    mono_bound hM hx hy 0 1 5087678475637573632 (by norm_num) (by norm_num),
    mono_bound hM hx hy 0 7 1681055153944 (by norm_num) (by norm_num),
    mono_bound hM hx hy 1 0 5087678475637573632 (by norm_num) (by norm_num),
    mono_bound hM hx hy 1 1 5765771819864710144 (by norm_num) (by norm_num),
    mono_bound hM hx hy 1 2 933393741060140032 (by norm_num) (by norm_num),
    mono_bound hM hx hy 1 4 18857473743064068 (by norm_num) (by norm_num),
    mono_bound hM hx hy 1 5 1865516360986216 (by norm_num) (by norm_num),
    mono_bound hM hx hy 1 6 12223427295881 (by norm_num) (by norm_num),
    mono_bound hM hx hy 2 1 933393741060140032 (by norm_num) (by norm_num),
    mono_bound hM hx hy 2 5 111080084224419 (by norm_num) (by norm_num),
    mono_bound hM hx hy 3 4 199743127040684 (by norm_num) (by norm_num),
    mono_bound hM hx hy 4 1 18857473743064068 (by norm_num) (by norm_num),
    mono_bound hM hx hy 4 3 199743127040684 (by norm_num) (by norm_num),
    mono_bound hM hx hy 5 1 1865516360986216 (by norm_num) (by norm_num),
    mono_bound hM hx hy 5 2 111080084224419 (by norm_num) (by norm_num),
    mono_bound hM hx hy 6 1 12223427295881 (by norm_num) (by norm_num),
    mono_bound hM hx hy 7 0 1681055153944 (by norm_num) (by norm_num)]

private theorem row_value5 (x y : ℝ) :
    eval row5 (x/512) (y/512) = 10^19*q5 x y := by
  simp only [eval,row5,q5,mono,Int.cast_ofNat,Int.cast_zero]
  ring

private theorem commute5 (x y : ℝ) : q5 x y = q5 y x := by
  unfold q5 mono
  ring

private theorem positive5 :
    Positive (Fin 2) (fun x => q5 (x 0) (x 1) - 81900000/10^8) := by
  simp only [q5,add_sub_cancel_left]
  repeat' first | apply Positive.add | apply pos_mono _ _ _ (by positivity)

private theorem growth5 (M x y : ℝ) (hM : 512 ≤ M) (hx : |x| ≤ M) (hy : |y| ≤ M) :
    q5 x y ≤ 100*M^11 := by
  have h₀ : 1 ≤ M^11 := one_le_pow₀ (by linarith only [hM])
  unfold q5
  linarith only [h₀,
    mono_bound hM hx hy 0 1 4632252675194104832 (by norm_num) (by norm_num),
    mono_bound hM hx hy 0 5 775444866272974 (by norm_num) (by norm_num),
    mono_bound hM hx hy 1 0 4632252675194104832 (by norm_num) (by norm_num),
    mono_bound hM hx hy 1 1 4662525719130118144 (by norm_num) (by norm_num),
    mono_bound hM hx hy 1 2 535812615240581696 (by norm_num) (by norm_num),
    mono_bound hM hx hy 1 4 3746462837254111 (by norm_num) (by norm_num),
    mono_bound hM hx hy 1 5 91117376310638 (by norm_num) (by norm_num),
    mono_bound hM hx hy 1 6 1079660124262 (by norm_num) (by norm_num),
    mono_bound hM hx hy 2 1 535812615240581696 (by norm_num) (by norm_num),
    mono_bound hM hx hy 2 5 4330937177813 (by norm_num) (by norm_num),
    mono_bound hM hx hy 4 1 3746462837254111 (by norm_num) (by norm_num),
    mono_bound hM hx hy 5 0 775444866272974 (by norm_num) (by norm_num),
    mono_bound hM hx hy 5 1 91117376310638 (by norm_num) (by norm_num),
    mono_bound hM hx hy 5 2 4330937177813 (by norm_num) (by norm_num),
    mono_bound hM hx hy 6 1 1079660124262 (by norm_num) (by norm_num)]

theorem row_value (i : Fin 6) (x y : ℝ) : eval (coeffs i) (x/512) (y/512) = 10^19*(polys i).Q x y := by
  fin_cases i
  · exact row_value0 x y
  · exact row_value1 x y
  · exact row_value2 x y
  · exact row_value3 x y
  · exact row_value4 x y
  · exact row_value5 x y

theorem commute (i : Fin 6) (x y : ℝ) : (polys i).Q x y = (polys i).Q y x := by
  fin_cases i
  · exact commute0 x y
  · exact commute1 x y
  · exact commute2 x y
  · exact commute3 x y
  · exact commute4 x y
  · exact commute5 x y

theorem positive (i : Fin 6) : Positive (Fin 2) (fun x => (polys i).Q (x 0) (x 1) - (polys i).C) := by
  fin_cases i
  · exact positive0
  · exact positive1
  · exact positive2
  · exact positive3
  · exact positive4
  · exact positive5

theorem growth (i : Fin 6) : ∀ M x y : ℝ, 512 ≤ M → |x| ≤ M → |y| ≤ M → (polys i).Q x y ≤ 100*M^11 := by
  fin_cases i
  · exact growth0
  · exact growth1
  · exact growth2
  · exact growth3
  · exact growth4
  · exact growth5

end Page.Twin
