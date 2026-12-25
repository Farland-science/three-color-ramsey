module

public import PageShape

@[expose] public section

/-! A strictly feasible price remains feasible under small simultaneous
changes to the thresholds, weights and diagonal allowance. -/
open Finset Real Profile Filter
open scoped Topology
noncomputable section
namespace Page
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I] {T : Config I} {d : ℝ}

theorem card_le {U : Test I} {buf amp cap : ℝ} (ha : Permit U buf amp cap) :
    Fintype.card I ≤ 3 := by
  simpa only [Col,Fintype.card_fin] using Fintype.card_le_of_injective U.col ha.inj

theorem Room.Ppos (h : Room T d) (j : I) : 0 < shiftedP T d j :=
  lt_trans (by norm_num) (h.min j)

theorem Room.Plt (h : Room T d) (j : I) : shiftedP T d j < 1 :=
  (sub_lt_self _ h.pos).trans (h.approved.pmax j)

theorem Room.Tlt (h : Room T d) (j : I) : d < shiftedT T d j :=
  lt_add_of_pos_left _ (h.approved.tpos j)

theorem Room.Tpos (h : Room T d) (j : I) : 0 < shiftedT T d j :=
  h.pos.trans (h.Tlt j)

private theorem price_at_zero (ha : T.certified) : price T 0 < T.C := by
  have he := ha.price
  simpa only [price,testPrice,auxPrice,signPrice,bill,cost,shiftedP,shiftedT,
    zero_add,add_zero,sub_zero,mul_zero,Real.exp_zero,one_mul,Real.exp_add,mul_assoc] using he

private theorem price_cont (ha : T.certified) : ContinuousAt (price T) 0 := by
  have he (j : I) (z : ℝ) (hg : Guard (T.p j) z) (hz : z ≤ 1) :
      ContinuousAt (fun d => entropy (shiftedP T d j) z) 0 := by
    have hp : 0 < shiftedP T 0 j := by
      rw [shiftedP,sub_zero]; exact lt_trans (by norm_num) (ha.pmin j)
    have hp' : ContinuousAt (fun d => shiftedP T d j) 0 :=
      continuousAt_const.sub continuousAt_id
    have hlog : 0 < 1-z + z/shiftedP T 0 j :=
      positive_ratio hp (by simpa only [shiftedP,sub_zero] using hg) hz
    unfold entropy
    apply ContinuousAt.add
    · exact (hp'.add ((continuousAt_const.sub hp').mul continuousAt_const)).mul
        ((continuousAt_const.add (continuousAt_const.div hp' hp.ne')).log hlog.ne')
    · exact ((continuousAt_const.sub hp').mul continuousAt_const).mul continuousAt_const
  have hc (z : I → ℝ) (hg : ∀ j, Guard (T.p j) (z j)) (hz : ∀ j, z j ≤ 1) :
      ContinuousAt (fun d => cost (shiftedT T d) (shiftedP T d) z) 0 := by
    exact tendsto_finsetSum _ fun j _ =>
      ((continuousAt_const.add continuousAt_id).mul (he j _ (hg j) (hz j)) :
        ContinuousAt (fun d => shiftedT T d j * entropy (shiftedP T d j) (z j)) 0)
  have ht (c : Col) : ContinuousAt (fun d => testPrice T d c) 0 :=
    Real.continuous_exp.continuousAt.comp (((hc (T.z c) (ha.zguard c) (ha.zle c)).add
      (continuousAt_const.mul continuousAt_id)))
  have hs : ContinuousAt (fun d => ∑ c, T.b c *
      ((Real.exp (-T.a c)+d)*testPrice T d c)) 0 :=
    tendsto_finsetSum _ fun c _ =>
      (continuousAt_const.mul ((continuousAt_const.add continuousAt_id).mul (ht c)) :
        ContinuousAt (fun d => T.b c*((Real.exp (-T.a c)+d)*testPrice T d c)) 0)
  have hu (a : Fin 6) : ContinuousAt (fun d => auxPrice T d a) 0 :=
    Real.continuous_exp.continuousAt.comp ((hc (T.w a) (ha.wguard a) (ha.whi a)).add
      (continuousAt_const.mul continuousAt_id))
  have hv : ContinuousAt (fun d => ∑ a, T.e a * auxPrice T d a) 0 :=
    tendsto_finsetSum _ fun a _ =>
      (continuousAt_const.mul (hu a) : ContinuousAt (fun d => T.e a*auxPrice T d a) 0)
  have hw : ContinuousAt (fun d => T.buf*2^(Fintype.card I)*signPrice T d) 0 := by
    unfold signPrice; fun_prop
  exact Real.continuous_exp.continuousAt.mul ((hs.add hv).add hw)

omit [Fintype I] [DecidableEq I] in
private theorem guard_open {p z : ℝ} (hg : Guard p z) :
    ∀ᶠ d : ℝ in 𝓝 0, Guard (p-d) z := by
  rcases hg with hl|⟨hl,hz⟩
  · exact Eventually.of_forall (fun _ => Or.inl hl)
  · filter_upwards [gt_mem_nhds (sub_pos.mpr hl)] with d hd
    exact Or.inr ⟨by linarith only [show d < p-24/100 from hd],hz⟩

theorem room_exists (ha : T.certified) : ∃ d, Room T d := by
  have hc : ContinuousAt (fun d => T.C*(1-d)^2) (0:ℝ) := by fun_prop
  have hp : price T 0 < T.C*(1-0)^2 := by simpa using price_at_zero ha
  have hm := (price_cont ha).eventually_lt hc hp
  have ht : ContinuousAt (fun d => ∑ j, shiftedT T d j) 0 :=
    (continuous_finsetSum _ fun j _ =>
      (continuous_const.add continuous_id : Continuous (fun d => shiftedT T d j))).continuousAt
  have hu := ht.eventually_lt (continuousAt_const (y:=T.cap)) (by
    simpa only [shiftedT,add_zero] using ha.total)
  have hv : ∀ᶠ d : ℝ in 𝓝 0, ∀ j, 1/20 < shiftedP T d j ∧ T.amp < shiftedP T d j := by
    apply Filter.eventually_all.2
    intro j
    have hj : ContinuousAt (fun d => shiftedP T d j) 0 := continuousAt_const.sub continuousAt_id
    exact (continuousAt_const.eventually_lt hj (by simpa only [shiftedP,sub_zero] using ha.pmin j)).and
      (continuousAt_const.eventually_lt hj (by simpa only [shiftedP,sub_zero] using ha.span j))
  have hz : ∀ᶠ d : ℝ in 𝓝 0, ∀ c j, Guard (shiftedP T d j) (T.z c j) :=
    Filter.eventually_all.mpr fun c => Filter.eventually_all.mpr fun j => guard_open (ha.zguard c j)
  have hw : ∀ᶠ d : ℝ in 𝓝 0, ∀ a j, Guard (shiftedP T d j) (T.w a j) :=
    Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr fun j => guard_open (ha.wguard a j)
  have htiny : ∀ᶠ d : ℝ in 𝓝 0, d < 1 := gt_mem_nhds zero_lt_one
  have hd : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
  have hi := ((hm.and (hu.and (hv.and (hz.and (hw.and htiny))))).filter_mono nhdsWithin_le_nhds).and hd
  obtain ⟨d,⟨hdm,hdu,hdv,hdz,hdw,hds⟩,hdp⟩ := hi.exists
  exact ⟨d,ha,hdp,hds,fun j => (hdv j).1,hdu.le,hdz,hdw,fun j => (hdv j).2,hdm⟩

end Page
