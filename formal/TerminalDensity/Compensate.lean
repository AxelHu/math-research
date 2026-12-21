import TerminalDensity.Initial

/-! The extra charge on ranks above k. The reflected centre is
shifted by the first time at which the input rank occurs. -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace TerminalDensity

def shifted (m : ℝ → ℝ) (h b y : ℝ) : ℝ :=
  if y < h then m y else if y < 2*b-h then m ((y+h)/2) else 0

theorem Profile.shifted {m : ℝ → ℝ} (hm : Profile m) (h b : ℝ) :
    Profile (TerminalDensity.shifted m h b) := by
  constructor
  · exact hm.meas.ite (measurableSet_lt measurable_id measurable_const)
      ((hm.meas.comp ((measurable_id.add measurable_const).div_const _)).ite
        (measurableSet_lt measurable_id measurable_const) measurable_const)
  · intro y
    unfold TerminalDensity.shifted
    split_ifs <;> first | exact hm.nn _ | exact le_rfl
  · intro y
    unfold TerminalDensity.shifted
    split_ifs <;> first | exact hm.top _ | exact zero_le_one

theorem eq_interval {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Ioo a b, f x = g x) :
    (∫ x in a..b, f x) = ∫ x in a..b, g x := by
  apply intervalIntegral.integral_congr_ae
  rw [uIoc_of_le hab]
  filter_upwards [not_ae_point b] with x hx
  exact fun hu => h x ⟨hu.1, hu.2.lt_of_ne hx⟩

theorem shifted_total {m : ℝ → ℝ} (hm : Profile m) {h b : ℝ} (hn : 0 ≤ h) (hb : h ≤ b) :
    prim (shifted m h b) (2*b) = 2 * prim m b - prim m h := by
  have hs := hm.shifted h b
  have first : prim (shifted m h b) h = prim m h := by
    apply eq_interval hn
    exact fun x hx => if_pos hx.2
  have mid : prim (shifted m h b) (2*b-h) - prim (shifted m h b) h =
      2 * (prim m b - prim m h) := by
    rw [hs.diff]
    have e : (∫ x in h..(2*b-h), shifted m h b x) =
        ∫ x in h..(2*b-h), m ((x+h)/2) := by
      apply eq_interval (by linarith)
      intro x hx
      rw [shifted, if_neg hx.1.not_gt, if_pos hx.2]
    rw [e, intervalIntegral.integral_comp_add_right (fun x => m (x/2)),
      intervalIntegral.integral_comp_div m (by norm_num), smul_eq_mul, hm.diff,
      show (h+h)/2 = h from by ring, show (2*b-h+h)/2 = b from by ring]
  have last : prim (shifted m h b) (2*b) - prim (shifted m h b) (2*b-h) = 0 := by
    rw [hs.diff]
    have e : (∫ x in (2*b-h)..(2*b), shifted m h b x) = ∫ _ in (2*b-h)..(2*b), (0 : ℝ) := by
      apply eq_interval (by linarith)
      intro x hx
      rw [shifted, if_neg (by linarith [hx.1] : ¬x < h), if_neg hx.1.not_gt]
    rw [e, intervalIntegral.integral_zero]
  linarith

namespace Ranks
variable (s : Ranks)

def H (i : ℕ) : ℝ := start (s.A i) s.b
def R (i : ℕ) (y : ℝ) : ℝ :=
  if i < s.k then 0 else shifted s.m (s.H i) s.b y

theorem H_nn (i : ℕ) : 0 ≤ s.H i := start_nn _ s.pos.le
theorem H_le (i : ℕ) : s.H i ≤ s.b := start_le _ _

theorem R_profile (i : ℕ) : Profile (s.R i) := by
  unfold R
  by_cases hi : i < s.k
  · simp only [if_pos hi]
    exact ⟨measurable_const, fun _ => le_rfl, fun _ => zero_le_one⟩
  · simp only [if_neg hi]
    exact s.activity.shifted _ _

theorem R_first {i : ℕ} (hi : s.k ≤ i) (hi0 : s.H i = 0) {u : ℝ}
    (hu : u ∈ Ioo 0 s.b) : s.R i (2*u) = s.m u := by
  rw [R, if_neg hi.not_gt, shifted, hi0, if_neg (by linarith [hu.1] : ¬2*u < 0),
    if_pos (by linarith [hu.2] : 2*u < 2*s.b-0), show (2*u+0)/2 = u from by ring]

theorem R_bound (i : ℕ) (hi : i < s.p) :
    ∀ᵐ y : ℝ, y ∈ Ioo 0 (2*s.b) → s.R i y ≤ s.B i y := by
  by_cases h : s.H i < s.b
  · have ha := (s.rows i).from_start (start_used h) s.pos.le
    filter_upwards [s.credit, not_ae_point (s.H i), half_add_ae ha (s.H i)] with y hy he hu
    intro hy'
    rw [R, shifted]
    split_ifs with hik hleft hright
    · exact (s.output i).nn _
    · exact hy hy' i hi
    · have hv : (y + s.H i)/2 ∈ Ioo (s.H i) s.b := by
        constructor <;> linarith [(le_of_not_gt hleft).lt_of_ne (Ne.symm he)]
      have h0 := hu hv
      rw [show 2*((y + s.H i)/2)-start (s.A i) s.b = y from by unfold H; ring] at h0
      exact h0
    · exact (s.output i).nn _
  · filter_upwards [s.credit] with y hy
    intro hy'
    rw [R, shifted]
    split_ifs with hik hleft hright
    · exact (s.output i).nn _
    · exact hy hy' i hi
    · linarith
    · exact (s.output i).nn _

end Ranks
end TerminalDensity
