import TerminalDensity.Compensate

/-! The differential lower bound on the doubled support, including
the remainder at the fractional rank and all higher layers. -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace TerminalDensity.Ranks

variable (s : Ranks)

def extra (u : ℝ) : ℝ :=
  min ((s.q - (s.k : ℝ) + 1) * s.m u) (((s.k : ℝ) - s.q) * (1 - s.m u))

theorem extra_profile : Profile s.extra := by
  refine ⟨(measurable_const.mul s.activity.meas).min
    (measurable_const.mul s.activity.om.meas), ?_, ?_⟩
  · intro x
    exact le_min (mul_nonneg (by linarith [s.qlo]) (s.activity.nn x))
      (mul_nonneg (sub_nonneg.mpr s.qhi) (s.activity.om.nn x))
  · intro x
    exact (min_le_left _ _).trans ((mul_le_mul_of_nonneg_right
      (by linarith [s.qhi] : s.q - (s.k : ℝ) + 1 ≤ 1) (s.activity.nn x)).trans
        (by simpa only [one_mul] using s.activity.top x))

theorem extra_zero {x : ℝ} (h : s.m x = 0) : s.extra x = 0 := by
  refine le_antisymm ((min_le_left _ _).trans ?_) (s.extra_profile.nn _)
  simp only [h, mul_zero, le_refl]

theorem upper_all : ∀ᵐ y : ℝ, y ∈ Ioo 0 (2*s.b) → ∀ i < s.p, s.R i y ≤ s.B i y := by
  have h : ∀ᵐ y : ℝ, ∀ i < s.p, y ∈ Ioo 0 (2*s.b) → s.R i y ≤ s.B i y := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    exact s.R_bound i
  exact h.mono fun _ hy ht i hi => hy i hi ht

theorem doubled : ∀ᵐ u : ℝ, u ∈ Ioo 0 s.b → u ∈ used s.m →
    ((s.k : ℝ) - (s.p : ℝ)/2)*s.m u + (s.q - (s.p : ℝ)/2)*(1-s.m u) + s.extra u ≤
    (s.p : ℝ)/2 - rate s.p s.X (2*u) - rate s.p s.R (2*u) := by
  obtain ⟨a, ha⟩ := s.initial
  have h : ∀ᵐ u : ℝ, ∀ i, 0 < a i → u ∈ Ioo 0 s.b → u ∈ used s.m →
      min 1 (a i + s.m u) ≤ s.B i (2*u) := by
    apply ae_all_iff.mpr
    intro i
    exact ae_all_iff.mpr (ha.double i)
  filter_upwards [h, scale_ae s.upper_all (show (2 : ℝ) ≠ 0 by norm_num),
    scale_ae s.cap_out (show (2 : ℝ) ≠ 0 by norm_num)] with u hu hr hx
  intro hu' hm
  have hi : 2*u ∈ Ioo 0 (2*s.b) := ⟨by linarith [hu'.1], by linarith [hu'.2]⟩
  have hbudget := layer_bound (a := a) (B := fun i => s.B i (2*u)) (R := fun i => s.R i (2*u))
    (z := s.m u) s.kp s.kmax s.qlo s.qhi ⟨s.activity.nn u, s.activity.top u⟩
    ha.mem ha.total ha.ordered (fun i hik => if_pos hik) (fun i hip _ => hr hi i hip)
    (fun i _ hp => hu i hp hu' hm) (fun i _ hik hp => s.R_first hik (ha.first i hp) hu')
  refine hbudget.trans ?_
  change rate s.p s.B (2*u) - (s.p : ℝ)/2 - rate s.p s.R (2*u) ≤ _
  linarith only [hx hi]

def later : ℝ := ∑ i ∈ Finset.Ico s.k s.p, (prim s.m s.b - prim s.m (s.H i))

theorem later_nn : 0 ≤ s.later := by
  exact Finset.sum_nonneg fun i _ => sub_nonneg.mpr (s.activity.rise (s.H_le i))

theorem total_R : cum s.p s.R (2*s.b) = ((s.p : ℝ) - (s.k : ℝ)) * prim s.m s.b + s.later := by
  unfold cum later
  rw [← Finset.sum_range_add_sum_Ico _ s.kmax]
  have hz : ∑ i ∈ Finset.range s.k, prim (s.R i) (2*s.b) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [prim, R, Finset.mem_range.mp hi]
  rw [hz, zero_add]
  have hnum : (s.p : ℝ) - s.k = ((Finset.Ico s.k s.p).card : ℝ) := by
    rw [Nat.card_Ico, Nat.cast_sub s.kmax]
  rw [hnum, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hik := (Finset.mem_Ico.mp hi).1
  unfold R
  simp only [if_neg hik.not_gt]
  rw [shifted_total s.activity (s.H_nn i) (s.H_le i)]
  ring

end TerminalDensity.Ranks
