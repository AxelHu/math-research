import CutOverlaps.PairSliceTube
import CutOverlaps.MeasureDimension

/-! Posterior grid convergence implies exact local dimension for
any isometric realization of the coded points. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Phase.Presentation
open Components Angles Cells Information

variable {A X I : Type*} [MeasurableSpace A] [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {f : A → Action X} (s : Presentation f I) [Fintype I]
    (ν : Measure (Path A)) [IsProbabilityMeasure ν] {D : ℝ}

omit [MeasurableSpace X] [BorelSpace X] in
theorem near_live : ∀ᵐ x ∂ν, ∀ L, 0 < ν.real (s.nearBall x L) := by
  refine ae_all_iff.mpr fun L => ?_
  filter_upwards [Angles.live_ae ν (s.coding.cell 0 (L+2))] with x pos
  exact pos.trans_le (measureReal_mono (s.fine_inside x L))

theorem near_rate (meas : Measurable s.point)
    (grid : ∀ᵐ x ∂ν, Tendsto (fun L : ℕ => bits (ν.real ((s.coding.cell 0 L).atPoint x)) / L)
      atTop (𝓝 D)) :
    ∀ᵐ x ∂ν, Tendsto (fun L : ℕ => bits (ν.real (s.nearBall x L)) / L)
      atTop (𝓝 D) := by
  apply almost_limit
  · intro t lt
    obtain ⟨a,ta,low⟩ := exists_between lt
    filter_upwards [grid,s.tube_law_price ν meas (sub_pos.mpr ta),s.near_live ν]
      with x hx hm hp
    filter_upwards [hx.eventually_const_lt low,hm,eventually_gt_atTop 0] with L h k pos
    have grow := bit_order (hp L)
      (measureReal_mono (s.tube_contains L ((s.coding.cell 0 L).mem x)))
    linarith only [grow,(lt_div_iff₀ (Nat.cast_pos.mpr pos)).mp h,k]
  intro t gt
  obtain ⟨a,high,at'⟩ := exists_between gt
  have big := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (2*a/(t-a)))
  filter_upwards [grid,ae_all_iff.mpr (fun L => Angles.live_ae ν (s.coding.cell 0 L))]
    with x hx alive
  obtain ⟨N,ready⟩ := eventually_atTop.1 (hx.eventually_lt_const high)
  filter_upwards [big,eventually_ge_atTop N] with L le ge
  have h := (div_lt_iff₀ (Nat.cast_pos.mpr (show 0 < L+2 by omega))).mp (ready (L+2) (by omega))
  rw [Nat.cast_add,Nat.cast_ofNat] at h
  have upper := bit_order (alive (L+2)) (measureReal_mono (s.fine_inside x L))
  linarith only [upper,h,(div_le_iff₀ (sub_pos.mpr at')).mp le]

theorem of_grid_rate {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] {u : Path A → Y} (meas : Measurable s.point)
    (mu : Measurable u) (iso : ∀ x y, dist (u x) (u y) = dist (s.point x) (s.point y))
    (nn : 0 ≤ D)
    (grid : ∀ᵐ x ∂ν, Tendsto (fun L : ℕ => bits (ν.real ((s.coding.cell 0 L).atPoint x)) / L)
      atTop (𝓝 D)) : Ball.Hausdorff (ν.map u) D := by
  letI := Measure.isProbabilityMeasure_map (μ := ν) mu.aemeasurable
  have mass (w : Path A) (n : ℕ) :
      (ν.map u).real (Metric.ball (u w) (period n)) = ν.real (s.nearBall w n) := by
    rw [measureReal_def,Measure.map_apply mu Metric.isOpen_ball.measurableSet]
    have eq : u ⁻¹' Metric.ball (u w) (period n) = s.nearBall w n := by
      ext x
      simp only [mem_preimage,Metric.mem_ball,iso,nearBall]
    rw [eq]
    rfl
  apply Ball.hausdorff _ nn
  apply (ae_map_iff mu.aemeasurable (Ball.measurable_dyadic (ν.map u) D)).mpr
  filter_upwards [s.near_live ν,s.near_rate ν meas grid] with w hw lim
  simp only [Ball.Dyadic,mass]
  exact ⟨hw,lim⟩

end CutOverlaps.Phase.Presentation
