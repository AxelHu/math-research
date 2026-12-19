import JointCap.GridSubfamilyAccuracy
import JointCap.GridRootContinuity
import JointCap.SmallPartitions

/-! Unconditional finite-time error bounds. The full invariant family
admits the ambient dimension as a cap. One larger cap works at once
for all its nonempty subfamilies, with no invariance requirement. -/

noncomputable section

open Real MeasureTheory

namespace JointCap

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Y]
  {μ : Measure V} {K : Set (V →L[ℝ] Y)} {X : Set V}
  {a : Family V} {b : ℝ → Family V} {R H J C n : ℝ}

theorem StoppedGrids.root_lowerSemicontinuous (s : StoppedGrids a μ K R H J C b)
    (ha : a.Valid μ K) (hp : ∀ i, 0 < a.p i) (hR : 0 ≤ R) (hn : 1 ≤ n) :
    (∀ q ≥ (0 : ℝ), LowerSemicontinuous (rootScore (Y := Y) b R q n)) ∧
      LowerSemicontinuous (peakRootScore (Y := Y) b R n) := by
  have hb := s.first n hn
  have ht := hb.duration s.duration ((neg_nonpos.mpr s.time).trans (zero_le_one.trans hn))
  exact rootScore_lowerSemicontinuous (hb.pos hp) (hb.valid ha).total (fun i => (ht i).1)
    (zero_lt_one.trans_le hn) hR

variable [BorelSpace Y] [IsProbabilityMeasure μ]

theorem StoppedGrids.all_accuracy (s : StoppedGrids a μ K R H J C b)
    (ha : a.Valid μ K) (hp : ∀ i, 0 < a.p i) (ht : ∀ i, 0 < a.duration i)
    (hx : a.Preserves X) (hR : 0 < R) (hr : ∀ x ∈ X, ‖x‖ ≤ R)
    (hK : IsCompact K) (hne : K.Nonempty) (hX : IsCompact X) (hμ : ∀ᵐ x ∂μ, x ∈ X) :
    GridOrderAccuracy μ K b R H J C 0 (Module.finrank ℝ Y : ℝ) :=
  s.rank_accuracy ha hp ht hx hR hr hK hne hX hμ le_rfl
    (fun _ hq hq' => small_local_criterion hK hX.measurableSet hμ hq hq')

/-- The order, the scale and the subfamily are chosen after the
constants. This is an error bound between finite-time observations. -/
theorem grid_full_accuracy (ha : a.Valid μ K) (hp : ∀ i, 0 < a.p i)
    (ht : ∀ i, 0 < a.duration i) (hx : a.Preserves X)
    (hK : IsCompact K) (hne : K.Nonempty) (hX : IsCompact X) (hμ : ∀ᵐ x ∂μ, x ∈ X) :
    ∃ R H J C : ℝ, ∃ b : ℝ → Family V, 1 ≤ R ∧ (∀ x ∈ X, ‖x‖ ≤ R) ∧
      IsGreatest (Set.range a.duration) H ∧ 0 < J ∧ StoppedGrids a μ K R H J C b ∧
      GridOrderAccuracy μ K b R H J C 0 (Module.finrank ℝ Y : ℝ) ∧
      ∃ B ≥ (0 : ℝ), ∀ S ⊆ K, S.Nonempty →
        GridOrderAccuracy μ S b R H J C 0 ((Module.finrank ℝ Y : ℝ) + B) := by
  obtain ⟨R, H, J, C, b, hR, hr, hH, hJ, s⟩ := stoppedGrids_exist ha hp ht hK hne hX hμ
  exact ⟨R, H, J, C, b, hR, hr, hH, hJ, s,
    s.all_accuracy ha hp ht hx (zero_lt_one.trans_le hR) hr hK hne hX hμ,
    s.subfamily_accuracy hp hK hX hμ⟩

end JointCap
