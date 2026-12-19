import JointCap.GridScaleData

/-! A strict bound below a root supremum gives an actual charge vector.
At the peak order one vector per observation works for all q > 1. -/

noncomputable section

open Real MeasureTheory

namespace JointCap

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {a : Family V} {P : V →L[ℝ] Y} {K : Set (V →L[ℝ] Y)}
  {R H J C n q v : ℝ}

def StrictCharges (a : Family V) (K : Set (V →L[ℝ] Y)) (R n q v : ℝ) : Prop :=
  ∀ P ∈ K, ∃ c : a.I → ℝ, Admissible a P R n c ∧ blockPressure a c q v < 0

theorem root_charge_of_lt (hp : ∀ i, 0 < a.p i) (htotal : ∑ i, a.p i = 1)
    (htime : ∀ i, n ≤ a.duration i) (hn : 0 < n)
    (hv : v < sSup (gridRoots a P R n q)) :
    ∃ c : a.I → ℝ, Admissible a P R n c ∧ blockPressure a c q v < 0 := by
  have hz := grid_probability_root P R n q hp htotal
  obtain ⟨w, ⟨c, hc, he⟩, hw⟩ := exists_lt_of_lt_csSup ⟨0, hz⟩ hv
  exact ⟨c, hc, (blockPressure_strictMono hp htotal htime hn c q hw).trans_eq he⟩

theorem peak_charge_of_lt (hp : ∀ i, 0 < a.p i) (htotal : ∑ i, a.p i = 1)
    (htime : ∀ i, n ≤ a.duration i) (hn : 0 < n)
    (hv : v < sSup (gridPeakRoots a P R n)) :
    ∃ c : a.I → ℝ, Admissible a P R n c ∧ ∀ q > 1, blockPressure a c q v < 0 := by
  obtain ⟨j, _⟩ := Finset.nonempty_of_sum_ne_zero (htotal.trans_ne one_ne_zero)
  have hz := grid_peak_probability_root P R n hp j htotal
  obtain ⟨w, ⟨c, hc, he⟩, hw⟩ := exists_lt_of_lt_csSup ⟨0, hz⟩ hv
  refine ⟨c, hc, ?_⟩
  intro q hq
  have hm : blockMoment a c q w ≤ 1 := by
    apply le_trans _ htotal.le
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_of_le_one_right (hp i).le (exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hq.le) (he.2 ⟨i, rfl⟩)))
  apply lt_of_lt_of_le (blockPressure_strictMono hp htotal htime hn c q hw)
  rw [blockPressure, if_neg hq.ne', div_le_iff₀ (sub_pos.mpr hq), zero_mul]
  exact log_nonpos (blockMoment_pos hp htotal c q w).le hm

variable [FiniteDimensional ℝ Y] [MeasurableSpace V] [MeasurableSpace Y]
  [BorelSpace V] {μ : Measure V} {b : ℝ → Family V}

theorem StoppedGrids.root_charges (s : StoppedGrids a μ K R H J C b)
    (ha : a.Valid μ K) (hp : ∀ i, 0 < a.p i) (hn : 1 ≤ n)
    (hr : ∀ P ∈ K, v < rootScore b R q n P) : StrictCharges (b n) K R n q v := by
  have hb := s.first n hn
  have ht := hb.duration s.duration ((neg_nonpos.mpr s.time).trans (zero_le_one.trans hn))
  exact fun P hP => root_charge_of_lt (hb.pos hp) (hb.valid ha).total
    (fun i => (ht i).1) (zero_lt_one.trans_le hn) (hr P hP)

theorem StoppedGrids.peak_charges (s : StoppedGrids a μ K R H J C b)
    (ha : a.Valid μ K) (hp : ∀ i, 0 < a.p i) (hn : 1 ≤ n)
    (hr : ∀ P ∈ K, v < peakRootScore b R n P) :
    ∀ q > 1, StrictCharges (b n) K R n q v := by
  have hb := s.first n hn
  have ht := hb.duration s.duration ((neg_nonpos.mpr s.time).trans (zero_le_one.trans hn))
  intro q hq P hP
  obtain ⟨c, hc, he⟩ := peak_charge_of_lt (hb.pos hp) (hb.valid ha).total
    (fun i => (ht i).1) (zero_lt_one.trans_le hn) (hr P hP)
  exact ⟨c, hc, he q hq⟩

end JointCap
