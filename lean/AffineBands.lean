module

public import AffinePair

@[expose] public section

/-! Soundness of the two-column bands. All real points in a checked band use
the same polynomial, masses and prices. Only the density thresholds vary. -/

open Real Page.Checked
namespace Page.Affine

private theorem bands_fraction (z : ℕ) : (fraction z).val = (z : ℝ) / 10^20 := by
  rw [fraction, scalar_val, Int.cast_natCast]

private theorem bands_rate (z : ℕ) : (scalar (-(z : ℤ) * 10^6)).val = -val z := by
  rw [scalar_val, val]
  push_cast
  ring

/-- The two outer exponential checks give the sum floor and the individual cap.
Equality of the first two rates makes the cap independent of their ordering. -/
private theorem bands_caps {s : Data} {i S H : ℕ} {p : Rates}
    (hv : verify2 s i S H = true) (hp : Region (realBook s i) p) :
    realBook s i 0 = realBook s i 1 ∧ (fraction S).val < 1 ∧
    (fraction S).val ≤ p 0 + p 1 ∧
    p 0 ≤ (fraction H).val ∧ p 1 ≤ (fraction H).val := by
  simp only [verify2, Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨⟨⟨⟨⟨heq, _⟩, _⟩, _⟩, _⟩, h₂⟩, h₀⟩ := hv
  have he : realBook s i 0 = realBook s i 1 := congrArg val heq
  have hs := exp_upper h₂
  have hh := exp_upper h₀
  rw [bands_rate, Cells.Fr.val_sub, one_val] at hs
  rw [bands_rate] at hh
  obtain ⟨_, hsum, hcap⟩ := hp
  rw [Fin.sum_univ_three] at hsum
  change exp (-(realBook s i 2)) < 1 - (fraction S).val at hs
  change exp (-(realBook s i 0)) < (fraction H).val at hh
  refine ⟨he, ?_, ?_, (hcap 0).trans hh.le, (hcap 1).trans ?_⟩
  · linarith only [hs, exp_pos (-(realBook s i 2))]
  · linarith only [hs, hsum, hcap 2]
  · rw [← he]
    exact hh.le

private theorem bands_domain {l h S : ℕ}
    (hl : 27 * 10^18 < l) (hh : h + 27 * 10^18 < S) :
    0.27 < (fraction l).val ∧ 0.27 < (fraction S).val - (fraction h).val := by
  have hl' : (27 : ℝ) * 10^18 < l := by exact_mod_cast hl
  have hh' : (h : ℝ) + 27 * 10^18 < S := by exact_mod_cast hh
  rw [bands_fraction, bands_fraction, bands_fraction]
  constructor
  · linarith only [hl']
  · linarith only [hh']

private theorem bands_mass {r : Raw 2}
    (ht : (r.comb 0).mass + (r.comb 1).mass < 8 * 10^28) :
    r.t 0 + r.t 1 < 8 := by
  have ht' : ((r.comb 0).mass : ℝ) + (r.comb 1).mass < 8 * 10^28 := by
    exact_mod_cast ht
  unfold Raw.t
  linarith only [ht']

/- Convexity argument adapted from PageWindows. Here the entropy domain
starts at 24/100 and the bound on the two masses is 8. -/
private theorem bands_exp {I : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ I f) :
    ConvexOn ℝ I (fun x => exp (f x)) := by
  refine ⟨hf.1, ?_⟩
  intro x hx y hy a b ha hb hab
  exact (exp_monotone (hf.2 hx hy ha hb hab)).trans
    (convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab)

private theorem bands_log {t : ℝ} (ht : 0 < t) (A : ℝ) :
    ConvexOn ℝ (Set.Ioi (24/100)) (fun x => -t * (A + log x)) := by
  have hc : Convex ℝ (Set.Ioi (24/100 : ℝ)) := convex_Ioi _
  have hl := strictConcaveOn_log_Ioi.concaveOn.subset
    (Set.Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 24/100)) hc
  simp only [neg_mul]
  exact (((concaveOn_const A hc).add hl).smul ht.le).neg

/-- The strict fee inequality propagates through the *closed* interval.
In particular no margin is lost at a shared boundary. -/
private theorem bands_interpolate {m : Fin 6} {r : Raw 2} {s l h u : ℝ}
    (P : Twin.Shape (Twin.polys m)) (ent : AffineEntropyClaim)
    (ht : 0 < r.t 0) (hk : 0 < r.t 1)
    (hl : 0.27 < l) (hh : 0.27 < s - h)
    (left : fee m r l (s-l)) (right : fee m r h (s-h))
    (hu : u ∈ Set.Icc l h) : fee m r u (s-u) := by
  let I := Set.Icc l h
  have hc : Convex ℝ I := convex_Icc _ _
  have cut : (24/100 : ℝ) < 0.27 := by norm_num
  have fst {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi (24/100)) f) :
      ConvexOn ℝ I f :=
    hf.subset (fun _ hx => (cut.trans hl).trans_le hx.1) hc
  have snd {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi (24/100)) f) :
      ConvexOn ℝ I (fun x => f (s-x)) :=
    (hf.comp_affineMap (AffineMap.const ℝ ℝ s -ᵥ AffineMap.id ℝ ℝ)).subset
      (fun _ hx => (cut.trans hh).trans_le (sub_le_sub_left hx.2 s)) hc
  have hneg : -(300/1000 : ℝ) ≤ 0 := by norm_num
  have tilt := (ent _ (hneg.trans P.tp.le) P.tu).2
  have beta := (ent _ (hneg.trans P.bp.le) P.bu).2
  have first := bands_exp ((fst (bands_log ht (r.a 0 / r.t 0))).add ((snd tilt).smul hk.le))
  have second := bands_exp ((snd (bands_log hk (r.a 1 / r.t 1))).add ((fst tilt).smul ht.le))
  have last := bands_exp (((convexOn_const (-r.a 2) hc).add
    ((fst beta).smul ht.le)).add ((snd beta).smul hk.le))
  have full : ConvexOn ℝ I (fun x =>
      Twin.charge (Twin.polys m) x (s-x) (r.t 0) (r.t 1)
        (r.a 0 / r.t 0) (r.a 1 / r.t 1) (r.a 2) + 4*2^8/10^11) :=
    ((first.add second).add (last.smul P.gp.le)).add_const _
  have sub := (full.convex_lt (Twin.polys m).C).ordConnected
  have lh := hu.1.trans hu.2
  exact (sub.out (x := l) ⟨Set.left_mem_Icc.mpr lh, left⟩
    (y := h) ⟨Set.right_mem_Icc.mpr lh, right⟩ hu).2

/-- Pass the very test produced by TwinClaim to Transfer. Its active prices
are t * (a / t), so positive masses identify the whole budget with Raw.a. -/
private theorem bands_transfer (transfer : Transfer) (twin : Twin.TwinClaim)
    {s : Data} {n i : ℕ} {d : Rates} {r : Raw 2} {m : Fin 6} {u v : ℝ}
    (P : Twin.Shape (Twin.polys m)) (auth : Authorized s n i r (by decide))
    (hu : 0.27 < u) (hu' : u < 1) (hv : 0.27 < v) (hv' : v < 1)
    (h₀ : u ≤ d 0) (h₁ : v ≤ d 1) (mass : r.t 0 + r.t 1 < 8)
    (paid : fee m r u v) : Window (realBook s) n (realBook s i) d := by
  obtain ⟨apos, tpos, bal⟩ := auth
  let T := Twin.paired (Twin.polys m) u v (r.t 0) (r.t 1)
    (r.a 0 / r.t 0) (r.a 1 / r.t 1) (r.a 2)
  have est : Estimate T := twin _ P u v _ _ _ _ _ hu hu' hv hv' (tpos 0) (tpos 1)
    mass (div_pos (apos 0) (tpos 0)) (div_pos (apos 1) (tpos 1)) (apos 2) paid
  have ht : T.t = r.t := by
    funext j
    fin_cases j <;> rfl
  have ha : T.a = r.a := by
    funext c
    fin_cases c
    · exact mul_div_cancel₀ _ (tpos 0).ne'
    · exact mul_div_cancel₀ _ (tpos 1).ne'
    · rfl
  refine transfer T (realBook s) n (realBook s i) d ?_ ?_ ?_ ?_ est
  · rw [ht]
    exact tpos
  · intro j
    fin_cases j
    · exact h₀
    · exact h₁
  · intro j
    fin_cases j <;> rfl
  · rw [ht, ha]
    exact bal

private theorem bands_window (mixRule : MixClaim) (transfer : Transfer)
    (fees : FeeSound) (twin : Twin.TwinClaim)
    (shapes : ∀ i, Twin.Shape (Twin.polys i)) (shape : AffineEntropyClaim)
    {s : Data} {n i S : ℕ} {b : Band} {d : Rates}
    (hb : checkBand s n i S b = true) (hs : (fraction S).val < 1)
    (hu : d 0 ∈ Set.Icc (fraction b.l).val (fraction b.h).val)
    (hv : (fraction S).val - d 0 ≤ d 1) :
    Window (realBook s) n (realBook s i) d := by
  simp only [checkBand, Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨hmix, hl⟩, _⟩, hh⟩, hmass⟩, fl⟩, fr⟩ := hb
  have auth := mixRule s n i b.r (by decide) hmix
  have ht := auth.2.1
  obtain ⟨lo, hi⟩ := bands_domain hl hh
  have bounds {x : ℝ} (hx : x ∈ Set.Icc (fraction b.l).val (fraction b.h).val) :
      0.27 < x ∧ x < 1 ∧ 0.27 < (fraction S).val - x ∧ (fraction S).val - x < 1 := by
    have hx₀ := lo.trans_le hx.1
    have hx₁ := hi.trans_le (sub_le_sub_left hx.2 (fraction S).val)
    exact ⟨hx₀, by linarith only [hs, hx₁], hx₁, by linarith only [hs, hx₀]⟩
  have endpoint {z : ℕ} {e : Evidence}
      (hz : (fraction z).val ∈ Set.Icc (fraction b.l).val (fraction b.h).val)
      (hf : checkFee S b.m b.r z e = true) :
      fee b.m b.r (fraction z).val ((fraction S).val - (fraction z).val) := by
    obtain ⟨hz₀, hz₀', hz₁, hz₁'⟩ := bounds hz
    have pos : (0 : ℝ) < 0.27 := by norm_num
    exact fees _ _ _ _ _ hf (ht 0) (ht 1) (pos.trans hz₀) hz₀'.le (pos.trans hz₁) hz₁'.le
  have lh := hu.1.trans hu.2
  have left := endpoint (Set.left_mem_Icc.mpr lh) fl
  have right := endpoint (Set.right_mem_Icc.mpr lh) fr
  have price := bands_interpolate (shapes b.m) shape (ht 0) (ht 1) lo hi left right hu
  obtain ⟨hu₀, hu₀', hu₁, hu₁'⟩ := bounds hu
  exact bands_transfer transfer twin (shapes b.m) auth hu₀ hu₀' hu₁ hu₁'
    le_rfl hv (bands_mass hmass) price

/-- A checked interval cover supplies a local window at every region point.
After sorting, keep the larger degree and lower only the smaller one. -/
theorem pair_sound (mixRule : MixClaim) (transfer : Transfer) (perm : PermutationClaim)
    (fees : FeeSound) (twin : Page.Twin.TwinClaim)
    (shapes : ∀ i, Page.Twin.Shape (Page.Twin.polys i))
    (shape : Page.AffineEntropyClaim) : PairSound := by
  intro s n i proof p hp
  obtain ⟨S, H, hv, cover⟩ := proof
  obtain ⟨he, hs, hsum, h₀, h₁⟩ := bands_caps hv hp
  have sorted (d : Rates) (order : d 1 ≤ d 0) (total : (fraction S).val ≤ d 0 + d 1)
      (cap : d 0 ≤ (fraction H).val) : Window (realBook s) n (realBook s i) d := by
    obtain ⟨b, hb, hl, hh⟩ := cover (d 0) (by linarith only [order, total]) cap
    exact bands_window mixRule transfer fees twin shapes shape hb hs ⟨hl, hh⟩
      (by linarith only [total])
  rcases le_total (p 1) (p 0) with h | h
  · exact sorted p h hsum h₀
  · refine perm (realBook s) n (realBook s i) p (Equiv.swap 0 1) ?_ ?_
    · intro c
      fin_cases c
      · exact he.symm
      · exact he
      · rfl
    · exact sorted _ h (by rw [add_comm]; exact hsum) h₁

end Page.Affine
