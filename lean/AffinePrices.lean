module

public import AffineBook
public import AffineTop
public import PageGrid

@[expose] public section

/-!
Triple price certificate for the compact affine comparison.

The grid lemmas below adapt the PageGrid argument of LowCostBase. The only
proposals are integer logarithm bounds and indices into their table. All
inequalities, coordinate identifications and mixture tests are kernel checks.
-/

open Finset
noncomputable section
namespace Page.Affine
namespace L12

/-! Rounding on PageGrid. The exponential lower bound takes a signed
10⁻¹⁶ input and returns an integer in units of 10⁻⁴⁰. -/

private def fixed (a : ℤ) : ℚ := a / (10^16 : ℚ)

private abbrev LogUp (x : ℚ) (a : ℤ) : Prop :=
  0 < x ∧ ⌈x * 10^16⌉₊ * 10^24 ≤ expFloor a

private abbrev LogLo (x : ℚ) (a : ℤ) : Prop :=
  0 < x ∧ 10^56 ≤ expFloor (-a) * ⌊x * 10^16⌋₊

private def denom (x : ℚ) := expFloor (-⌈x * 10^16⌉)
private def num (x : ℚ) := 10^56 / denom x + 1
private def expHi (x : ℚ) : ℚ := num x / (10^16 : ℚ)
private abbrev ExpOK (x : ℚ) : Prop := 10^56 ≤ denom x * num x

private theorem log_up {x : ℚ} {a : ℤ} (h : LogUp x a) :
    Real.log (x : ℝ) ≤ (fixed a : ℝ) := by
  refine log_upper_grid _ _ a ⌈x * 10^16⌉₊ (Rat.cast_pos.mpr h.1) ?_ ?_ h.2
  · unfold fixed
    push_cast
    exact le_rfl
  · apply (le_div_iff₀ (by positivity : (0:ℝ) < 10^16)).mpr
    have hc := (Rat.cast_le (K := ℝ)).mpr (Nat.le_ceil (x * 10^16))
    push_cast at hc
    exact hc

private theorem log_lo {x : ℚ} {a : ℤ} (h : LogLo x a) :
    (fixed a : ℝ) ≤ Real.log (x : ℝ) := by
  refine log_lower_grid _ _ a ⌊x * 10^16⌋₊ ?_ ?_ h.2
  · unfold fixed
    push_cast
    exact le_rfl
  · apply (div_le_iff₀ (by positivity : (0:ℝ) < 10^16)).mpr
    have hc := (Rat.cast_le (K := ℝ)).mpr
      (Nat.floor_le (mul_nonneg h.1.le (by positivity) : 0 ≤ x * 10^16))
    push_cast at hc
    exact hc

private theorem exp_hi {x : ℚ} {r : ℝ} (h : ExpOK x) (hr : r ≤ (x:ℝ)) :
    Real.exp r ≤ (expHi x : ℝ) := by
  refine exp_upper_grid _ _ ⌈x * 10^16⌉ (num x) (hr.trans ?_) ?_ h
  · apply (le_div_iff₀ (by positivity : (0:ℝ) < 10^16)).mpr
    have hc := (Rat.cast_le (K := ℝ)).mpr (Int.le_ceil (x * 10^16))
    push_cast at hc
    exact hc
  · unfold expHi
    push_cast
    exact le_rfl

private theorem cap : Real.exp (-0.97706) < upper := by
  have h : ExpOK (-0.97706) ∧ expHi (-0.97706) < 0.3764161373 := by decide +kernel
  have h' := (Rat.cast_lt (K := ℝ)).mpr h.2
  rw [Rat.cast_ofScientific] at h'
  exact (exp_hi h.1 (by rw [Rat.cast_neg, Rat.cast_ofScientific])).trans_lt h'

private theorem base : (2.93118:ℝ) < Real.log (75/4) := by
  have h : ExpOK 2.93118 ∧ expHi 2.93118 < 75/4 := by decide +kernel
  have h' := (Rat.cast_lt (K := ℝ)).mpr h.2
  push_cast at h'
  apply (Real.lt_log_iff_exp_lt (by norm_num)).mpr
  exact (exp_hi h.1 (by rw [Rat.cast_ofScientific])).trans_lt h'

/-! One shared row for every distinct coordinate. Check both entropy
coefficients and both logarithm domains, also for the negative tilt. -/

private structure Hint where
  a : ℤ
  b : ℤ

private def entHi (p z : ℚ) (d : Hint) : ℚ :=
  (p+(1-p)*z)*fixed d.a + (1-p)*(1-z)*fixed d.b

private abbrev EntOK (p z : ℚ) (d : Hint) : Prop :=
  0 ≤ p+(1-p)*z ∧ 0 ≤ (1-p)*(1-z) ∧
  LogUp (1-z+z/p) d.a ∧ LogUp (1-z) d.b

private theorem ent_hi {p z : ℚ} {d : Hint} (h : EntOK p z d) :
    entropy p z ≤ (entHi p z d : ℝ) := by
  obtain ⟨ha, hb, hx, hy⟩ := h
  have ca := (Rat.cast_nonneg (K := ℝ)).mpr ha
  have cb := (Rat.cast_nonneg (K := ℝ)).mpr hb
  have ax := log_up hx
  have ay := log_up hy
  unfold entHi entropy
  push_cast at ca cb ax ay ⊢
  exact add_le_add (mul_le_mul_of_nonneg_left ax ca) (mul_le_mul_of_nonneg_left ay cb)

private structure Row where
  p : ℚ
  lo : ℤ
  active : Hint
  extra : Hint
  cross : Hint

private abbrev Row.OK (r : Row) : Prop :=
  LogLo r.p r.lo ∧ EntOK r.p 0.292 r.active ∧
  EntOK r.p (-0.300) r.extra ∧ EntOK r.p 0.785 r.cross

/-! Direct prices. In the active exponent the lower bound for log p
is subtracted with nonnegative multiplier t. -/

private def t (b : Raw 3) (i : Col) : ℚ := ((b.comb i).mass:ℚ)/10^28
private def a (b : Raw 3) (i : Col) : ℚ := (b.price i:ℚ)/10^42
private def c (i : Col) : ℚ := if i=0 then 0.075 else 0
private def buffer : ℚ := 8*(1/10^14)*2^14
private def threshold : ℚ := 73667037281372667904/10^20

private def act (b : Raw 3) (w : Col → Row) (i : Col) : ℚ :=
  0.292*0.075+(1-0.292)*c i+
    (∑ j ∈ univ.erase i, t b j * entHi (w j).p 0.292 (w j).active)-
    (a b i+t b i*fixed (w i).lo)

private def extra (b : Raw 3) (w : Col → Row) (i : Col) : ℚ :=
  -0.300*c i + t b i * entHi (w i).p (-0.300) (w i).extra

private def cross (b : Raw 3) (w : Col → Row) (i : Col) : ℚ :=
  0.785*(0.075-c i)+
    ∑ j ∈ univ.erase i, t b j * entHi (w j).p 0.785 (w j).cross

private def price (b : Raw 3) (w : Col → Row) : ℚ :=
  ∑ i, (expHi (act b w i) + expHi (extra b w i) *
    (0.0000395 + 0.0000005 * expHi (cross b w i)))

private abbrev PriceOK (b : Raw 3) (w : Col → Row) : Prop :=
  (∀ i, ExpOK (act b w i) ∧ ExpOK (extra b w i) ∧ ExpOK (cross b w i)) ∧
  price b w + buffer + 0.0000169720206755 < threshold

private theorem cast_t (b : Raw 3) (i : Col) : (t b i : ℝ) = b.t i := by
  unfold t Raw.t
  push_cast
  rfl

private theorem cast_a (b : Raw 3) (i : Col) : (a b i : ℝ) = b.a i := by
  unfold a Raw.a
  push_cast
  rfl

private theorem cast_c (i : Col) : (c i : ℝ) = shift i := by
  unfold c shift
  split
  · exact Rat.cast_ofScientific _ _ _
  · exact Rat.cast_zero

private theorem cast_buffer : (buffer : ℝ) = allowance := by
  unfold buffer allowance tiny
  push_cast
  rfl

private theorem cast_threshold : (threshold : ℝ) = qConst := by
  unfold threshold qConst
  push_cast
  rfl

private theorem price_sound {b : Raw 3} {w : Col → Row}
    (hw : ∀ i, (w i).OK) (h : PriceOK b w) :
    fee3 b (toRates (fun i => (w i).p)) + allowance + 0.0000169720206755 < qConst := by
  have ht : ∀ i, 0 ≤ b.t i := by
    intro i
    unfold Raw.t
    positivity
  have bound := (Rat.cast_lt (K := ℝ)).mpr h.2
  rw [Rat.cast_add, Rat.cast_add, cast_buffer, Rat.cast_ofScientific, cast_threshold] at bound
  refine lt_of_le_of_lt (add_le_add (add_le_add ?_ le_rfl) le_rfl) bound
  unfold fee3 toRates price
  rw [Rat.cast_sum]
  refine sum_le_sum fun i _ => ?_
  obtain ⟨ha, he, hc⟩ := h.1 i
  rw [Rat.cast_add, Rat.cast_mul, Rat.cast_add, Rat.cast_mul,
    Rat.cast_ofScientific, Rat.cast_ofScientific]
  refine add_le_add (exp_hi ha ?_) (mul_le_mul (exp_hi he ?_)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (exp_hi hc ?_) (by norm_num)))
    (by positivity) (by exact Rat.cast_nonneg.mpr (by unfold expHi; positivity)))
  · unfold act
    push_cast
    simp only [cast_t, cast_a, cast_c]
    refine sub_le_sub (add_le_add le_rfl (sum_le_sum fun j _ => ?_))
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (log_lo (hw i).1) (ht i)))
    have hj := ent_hi (hw j).2.1
    rw [Rat.cast_ofScientific] at hj
    exact mul_le_mul_of_nonneg_left hj (ht j)
  · have hi := ent_hi (hw i).2.2.1
    rw [Rat.cast_neg, Rat.cast_ofScientific] at hi
    unfold extra
    push_cast
    simp only [cast_t, cast_c]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hi (ht i))
  · unfold cross
    push_cast
    simp only [cast_t, cast_c]
    refine add_le_add le_rfl (sum_le_sum fun j _ => ?_)
    have hj := ent_hi (hw j).2.2.2
    rw [Rat.cast_ofScientific] at hj
    exact mul_le_mul_of_nonneg_left hj (ht j)

-- BEGIN L12 GRID
private def row (p : ℚ) (l d e f : ℤ) : Row :=
  ⟨p, l, ⟨d, -3453111852883630⟩, ⟨e, 2623642644675224⟩, ⟨f, -15371172508533998⟩⟩

private def rows : Fin 30 → Row := ![
  row (1235838627/5000000000) (-13976881226028889) 6362508583632166 (-24505133520995492) 12211192604390219,
  row (21065902151/80000000000) (-13343709131491311) 5971323035294272 (-18281030767707359) 11619378382034346,
  row (16122547643/60000000000) (-13141257952620565) 5848250025313236 (-16952619797330305) 11430675237170302,
  row (2235838627/8000000000) (-12748251593856904) 5612134382312686 (-14846692387390368) 11065108373483497,
  row (68367642929/240000000000) (-12557392672343412) 5498807319136288 (-13988924606909387) 10887941016340076,
  row (8707515881/30000000000) (-12370108345764639) 5388458353776839 (-13227182260788064) 10714329533865935,
  row (23650870389/80000000000) (-12186267174962782) 5280965155435158 (-12544306868502539) 10544142538025246,
  row (36122547643/120000000000) (-12005744839692966) 5176212305181272 (-11927277588347762) 10377255759485976,
  row (48594224897/160000000000) (-11916691206686183) 5124829208475735 (-11640206189780419) 10295012938861349,
  row (14707515881/48000000000) (-11828423633634132) 5074090797193292 (-11365984412251545) 10213551542631935,
  row (148367642929/480000000000) (-11740928365053593) 5023984373019277 (-11103671832183779) 10132857821620314,
  row (6235838627/20000000000) (-11654192003398375) 4974497583762284 (-10852424446827209) 10052918384573231,
  row (150952611167/480000000000) (-11568201496747325) 4925618411217547 (-10611482025587235) 9973720185849645,
  row (76122547643/240000000000) (-11482944127017192) 4877335159551951 (-10380157465873891) 9895250513633639,
  row (10235838627/32000000000) (-11398407498673760) 4829636444184096 (-10157827784135142) 9817496978645567,
  row (38707515881/120000000000) (-11314579527916127) 4782511181134448 (-9943926449759949) 9740447503326377,
  row (26235838627/80000000000) (-11149002720851705) 4689938118285454 (-9539386549804093) 9588413918292137,
  row (158707515881/480000000000) (-11067231184430156) 4644469563807494 (-9347842641777505) 9513407120882744,
  row (1/3) (-10986122886686587) 4599532933923304 (-9162907318737732) 9439058989075336,
  row (53764161373/160000000000) (-10905667155233861) 4555118502793875 (-8984214312385168) 9365358856661548,
  row (81292484119/240000000000) (-10825853573229412) 4511216789927040 (-8811425668494073) 9292296312965068,
  row (13764161373/40000000000) (-10668112419672164) 4424914776374147 (-8482334711387602) 9148043578433548,
  row (83877452357/240000000000) (-10512820902426076) 4340555662006561 (-8173398472495397) 9006222310973083,
  row (21292484119/60000000000) (-10359904100392458) 4258071663968577 (-7882685575079099) 8866757638367996,
  row (5764161373/16000000000) (-10209290477912020) 4177398235067004 (-7608517055040824) 8729578073645001,
  row (174217325309/480000000000) (-10134825880058127) 4137721149064287 (-7477170886134874) 8661823742953932,
  row (43877452357/120000000000) (-10060911683818597) 4098473866986015 (-7349424843992627) 8594615314127972,
  row (89047388833/240000000000) (-9914702365184321) 4021239908049962 (-7104118410169650) 8461804055184191,
  row (35877452357/96000000000) (-9842391613415443) 3983239242643025 (-6986273351029262) 8396185607717545,
  row (3764161373/10000000000) (-9770599994485923) 3945640394269681 (-6871457709473548) 8331081817391677]

private def lookup : Fin 35 → Col → Col → Fin 30 := ![
  ![![26, 26, 2], ![29, 24, 1], ![29, 29, 0]],
  ![![26, 26, 2], ![29, 21, 3], ![29, 24, 1]],
  ![![26, 22, 4], ![29, 21, 3], ![26, 26, 2]],
  ![![23, 23, 5], ![26, 22, 4], ![26, 26, 2]],
  ![![26, 18, 7], ![29, 16, 6], ![29, 21, 3]],
  ![![27, 15, 9], ![29, 14, 8], ![29, 16, 6]],
  ![![28, 13, 10], ![29, 11, 11], ![29, 14, 8]],
  ![![27, 15, 9], ![28, 13, 10], ![29, 14, 8]],
  ![![26, 18, 7], ![27, 15, 9], ![29, 16, 6]],
  ![![23, 23, 5], ![27, 20, 5], ![29, 21, 3]],
  ![![23, 23, 5], ![26, 18, 7], ![27, 20, 5]],
  ![![23, 20, 9], ![26, 18, 7], ![23, 23, 5]],
  ![![24, 16, 11], ![26, 18, 7], ![23, 20, 9]],
  ![![23, 17, 12], ![24, 16, 11], ![23, 20, 9]],
  ![![23, 15, 15], ![24, 16, 11], ![23, 17, 12]],
  ![![24, 16, 11], ![27, 15, 9], ![26, 18, 7]],
  ![![25, 15, 12], ![27, 15, 9], ![24, 16, 11]],
  ![![23, 15, 15], ![25, 15, 12], ![24, 16, 11]],
  ![![27, 12, 12], ![29, 11, 11], ![27, 15, 9]],
  ![![26, 13, 13], ![27, 12, 12], ![27, 15, 9]],
  ![![25, 15, 12], ![26, 13, 13], ![27, 15, 9]],
  ![![23, 15, 15], ![26, 13, 13], ![25, 15, 12]],
  ![![22, 22, 7], ![23, 20, 9], ![23, 23, 5]],
  ![![21, 21, 11], ![23, 20, 9], ![22, 22, 7]],
  ![![22, 18, 13], ![23, 17, 12], ![23, 20, 9]],
  ![![22, 18, 13], ![23, 15, 15], ![23, 17, 12]],
  ![![21, 21, 11], ![22, 18, 13], ![23, 20, 9]],
  ![![21, 19, 14], ![22, 18, 13], ![21, 21, 11]],
  ![![21, 16, 16], ![22, 18, 13], ![21, 19, 14]],
  ![![21, 16, 16], ![23, 15, 15], ![22, 18, 13]],
  ![![20, 20, 15], ![21, 19, 14], ![21, 21, 11]],
  ![![20, 20, 15], ![21, 16, 16], ![21, 19, 14]],
  ![![20, 17, 17], ![21, 16, 16], ![20, 20, 15]],
  ![![19, 19, 16], ![20, 17, 17], ![20, 20, 15]],
  ![![18, 18, 18], ![20, 17, 17], ![19, 19, 16]]]
-- END L12 GRID

private def vertex (i : Fin 35) (j k : Col) := rows (lookup i j k)

/-! Split the finite checks by index. Coordinate equalities are tested
against the supplied patches, including at all repeated vertices. -/

private abbrev PatchOK (i : Fin 35) : Prop :=
  verifyMix data 1414 0 (patches i).ctrl = true ∧
  (∑ k, t (patches i).ctrl k) ≤ 6.30471036580217 ∧
  ∀ j, (∀ k, (vertex i j k).p = (patches i).verts j k) ∧
    PriceOK (patches i).ctrl (vertex i j)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem row_checks : ∀ n, (rows n).OK := by
  intro n
  fin_cases n <;> decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem patch_checks : ∀ i, PatchOK i := by
  intro i
  fin_cases i <;> decide +kernel

private theorem total (i : Fin 35) :
    (∑ k, (patches i).ctrl.t k) ≤ 6.30471036580217 := by
  have h := (Rat.cast_le (K := ℝ)).mpr (patch_checks i).2.1
  rw [Rat.cast_sum, Rat.cast_ofScientific] at h
  simpa only [cast_t] using h

private theorem margin (i : Fin 35) (j : Col) :
    fee3 (patches i).ctrl (toRates ((patches i).verts j)) + allowance +
      0.0000169720206755 < qConst := by
  obtain ⟨coords, fee⟩ := (patch_checks i).2.2 j
  rw [← show (fun k => (vertex i j k).p) = (patches i).verts j from funext coords]
  exact price_sound (fun k => row_checks (lookup i j k)) fee

end L12

theorem prices : PriceCertificate data where
  bound := L12.cap
  goal := L12.base
  mixtures i := (L12.patch_checks i).1
  small i := (L12.total i).trans_lt (by norm_num)
  fees i j := lt_of_le_of_lt (le_add_of_nonneg_right (by norm_num)) (L12.margin i j)

end Page.Affine
