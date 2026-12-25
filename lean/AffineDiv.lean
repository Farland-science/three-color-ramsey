module

public import AffineGrid

@[expose] public section
open Page.Cells Page.Checked
namespace Page.Checked
theorem div_sound : DivSound := by
  intro p z l hp hp1 hz hz1 h
  simp only [divTest, Bool.and_eq_true] at h
  obtain ⟨hr, hl⟩ := h
  have hq := (smaller_iff _ _).mp hr
  rw [Fr.val_add, Fr.val_mul, Fr.val_sub, one_val, Fr.val_mul] at hq
  have hcomp := sub_pos.mpr hz1
  have hratio : Real.log (1 - z.val + z.val / p.val) < (scalar l.lr).val := by
    apply (Real.log_lt_iff_lt_exp (add_pos hcomp (div_pos hz hp))).mpr
    apply (mul_lt_mul_iff_right₀ hp).mp
    rw [mul_add, mul_div_cancel₀ _ hp.ne']
    exact hq.trans_le (mul_le_mul_of_nonneg_left (under_le _) hp.le)
  have hzlog := log_upper (x := one - z) (by rwa [Fr.val_sub, one_val]) hl
  rw [Fr.val_sub, one_val] at hzlog
  -- The second mass may vanish at p = 1.
  simp only [entropy, divCeil, Fr.val_add, Fr.val_mul, Fr.val_sub, one_val]
  rw [show p.val + (1 - p.val) * z.val = p.val * (1 - z.val) + z.val by ring,
      show 1 - (p.val * (1 - z.val) + z.val) = (1 - p.val) * (1 - z.val) by ring]
  exact add_le_add
    (mul_le_mul_of_nonneg_left hratio.le (add_pos (mul_pos hp hcomp) hz).le)
    (mul_le_mul_of_nonneg_left hzlog.le (mul_nonneg (sub_nonneg.mpr hp1) hcomp.le))


end Page.Checked
