import ConditionalPowers.GPCountUpper
import ConditionalPowers.GPCountTransport

/-! A Lebesgue density point sees almost all the length of its own
projected cylinder, in the natural scale. This works at overlaps. -/

noncomputable section
set_option maxHeartbeats 930000
namespace ConditionalPowers.GPCountRecovery

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw

open GPBranchCount GPCountBudget GPCountTransport GPCountUpper GPRecurrentDensity

theorem eventually_inside {U : Set ℂ} (op : IsOpen U) {x : Stream}
    (hx : tiny.code x ∈ U) : ∀ᶠ n in atTop, cell (addr n x) ⊆ U := by
  obtain ⟨ε,pos,sub⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds hx)
  filter_upwards [(tendsto_nhdsWithin_iff.mp shrinks).1.eventually (gt_mem_nhds pos)]
    with n hn z hz
  have hc := prefix_mem (addr n x) x (fun _ => rfl)
  have h := (edist_le_ediam_of_mem hz hc).trans (small (addr n x))
  rw [edist_dist] at h
  have pr : 0 ≤ r n := mul_nonneg (by norm_num) (rad_pos n).le
  exact sub (mem_ball.mpr (((ENNReal.ofReal_le_ofReal_iff pr).mp h).trans_lt hn))

theorem recover (v : Circle) (U : Set ℂ) (A : Set ℝ) (n : ℕ) (x : Stream)
    (inside : cell (addr n x) ⊆ U) :
    tailLength v n ≤ returned v U A n x +
      50 * (volume (Aᶜ ∩ closedBall (obs v x) (r n)) / volume (closedBall (obs v x) (r n))) := by
  let w := addr n x
  have mem : obs v x ∈ Y v w := mem_image_of_mem _ (prefix_mem w x (fun _ => rfl))
  have sub : Y v w ⊆ (Y v w ∩ A) ∪ (Aᶜ ∩ closedBall (obs v x) (r n)) := by
    intro z hz
    by_cases h : z ∈ A
    · exact Or.inl ⟨hz,h⟩
    exact Or.inr ⟨h,Y_near v w mem hz⟩
  have eq : ENNReal.ofReal (scale n) * volume (Y v w) = tailLength v n := by
    rw [Y_length,← mul_assoc,← ENNReal.ofReal_mul (scale_pos n).le,radius,
      mul_inv_cancel₀ (scale_pos n).ne',ENNReal.ofReal_one,one_mul]
    rfl
  rw [single v U A n x inside,← normalized A,← mul_add,← eq]
  gcongr
  exact (measure_mono sub).trans (measure_union_le ..)

variable {v : Circle} {i : ℕ → ℕ} {L : ℝ≥0∞}

theorem at_density (hi : Tendsto i atTop atTop) (ht : Tendsto (tailLength v ∘ i) atTop (𝓝 L))
    {U : Set ℂ} (op : IsOpen U) {A : Set ℝ} {x : Stream} (hx : tiny.code x ∈ U)
    (den : Tendsto (fun r => volume (Aᶜ ∩ closedBall (obs v x) r) /
      volume (closedBall (obs v x) r)) (𝓝[>] 0) (𝓝 0)) :
    L ≤ liminf (fun j => returned v U A (i j) x) atTop := by
  have err := ENNReal.Tendsto.const_mul (den.comp (shrinks.comp hi))
    (Or.inr (by norm_num : (50 : ℝ≥0∞) ≠ ∞))
  rw [mul_zero] at err
  refine (le_liminf_iff).mpr fun b hb => ?_
  have cmp := ((tendsto_const_nhds (x := b)).add err).eventually_lt ht (by rwa [add_zero])
  filter_upwards [cmp,hi.eventually (eventually_inside op hx)] with j hj h
  by_contra! less
  exact hj.not_ge ((recover v U A (i j) x h).trans (add_le_add less le_rfl))

theorem lower_integral (ac : sigma v ≪ volume) (hi : Tendsto i atTop atTop)
    (ht : Tendsto (tailLength v ∘ i) atTop (𝓝 L)) {U : Set ℂ} (op : IsOpen U)
    {A : Set ℝ} (ma : MeasurableSet A) :
    L * (tiny.natural.restrict U).map (project v) A ≤
      liminf (fun j => ∫⁻ y in A, part v U (i j) y) atTop := by
  have mo := (continuous_project v).measurable
  have mc := tiny.code_continuous.measurable
  let B := tiny.code ⁻¹' (project v ⁻¹' A ∩ U)
  have mb : MeasurableSet B := mc ((mo ma).inter op.measurableSet)
  have den := (Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet
    (volume : Measure ℝ) ma.compl).filter_mono ac.ae_le
  rw [sigma,tiny.projected_law] at den
  have car := ae_of_ae_map (mo.comp mc).aemeasurable den
  rw [Measure.map_apply mo ma,Measure.restrict_apply (mo ma),
    System.natural,Measure.map_apply mc ((mo ma).inter op.measurableSet)]
  have base : ∫⁻ x, B.indicator (fun _ => L) x ∂productLaw 169 = L * productLaw 169 B := by
    rw [lintegral_indicator mb,setLIntegral_const]
  rw [← base]
  have fatou := lintegral_liminf_le (μ := productLaw 169)
    (fun j => measurable_returned v U A (i j))
  simp_rw [transport] at fatou
  refine (lintegral_mono_ae ?_).trans fatou
  filter_upwards [car] with x hx
  by_cases h : x ∈ B
  · rw [Set.indicator_of_mem h]
    rw [Set.indicator_of_notMem (show (project v ∘ tiny.code) x ∉ Aᶜ from not_not.mpr h.1)] at hx
    exact at_density hi ht op h.2 hx
  rw [Set.indicator_of_notMem h]
  exact bot_le

end ConditionalPowers.GPCountRecovery
