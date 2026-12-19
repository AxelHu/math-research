import ProductFibres.PartDimension

/-! Similarities in the target and domination after mapping in the
source. These are the two ways in which a prefix changes the law. -/
noncomputable section
namespace ProductFibres.Slopes
open ConditionalPowers.FibreMeasure MeasureTheory Metric Filter Topology Set Real

theorem similarity {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {ν : Measure Y} {d c : ℝ} (h : exactLocal ν d) (f : Y ≃ₜ Y)
    (hc : 0 < c) (hf : ∀ x y, dist (f x) (f y) = c*dist x y) :
    exactLocal (ν.map f) d := by
  apply f.measurableEmbedding.ae_map_iff.mpr
  filter_upwards [h] with x hx
  refine (scale (inv_pos.mpr hc) hx).congr ?_
  intro r
  have he : f ⁻¹' ball (f x) r = ball x (c⁻¹*r) := by
    ext y
    rw [mem_preimage,mem_ball,mem_ball,hf,lt_inv_mul_iff₀ hc]
  change log _ / _ = log ((ν.map f).real (ball (f x) r)) / log r
  unfold Measure.real
  rw [Measure.map_apply f.measurableEmbedding.measurable measurableSet_ball,he]

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y]
  [BorelSpace Y]

theorem shift_scale {ν : Measure Y} {d c : ℝ} (h : exactLocal ν d) (b : Y) (hc : 0 < c) :
    exactLocal (ν.map (fun y => b + c • y)) d := by
  apply similarity h ((Homeomorph.smulOfNeZero c hc.ne').trans (Homeomorph.addLeft b)) hc
  intro x y
  change dist (b + c • x) (b + c • y) = _
  rw [dist_add_left,dist_smul₀,Real.norm_eq_abs,abs_of_pos hc]

variable [SecondCountableTopology Y] [HasBesicovitchCovering Y]
  {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Transfer between observations when their outputs differ by an
affine change of scale after taking one positive-probability branch. -/
theorem through_prefix (P Q : X → Y) (hp : Measurable P) (hq : Measurable Q)
    (f : X → X) (hf : Measurable f) (hac : μ.map f ≪ μ)
    (b : Y) {c : ℝ} (hc : 0 < c) (he : ∀ x, P (f x) = b + c • Q x)
    {d e : ℝ} (hd : exactLocal (μ.map P) d) (he' : exactLocal (μ.map Q) e) :
    e = d := by
  have hpart : μ.map (P ∘ f) ≪ μ.map P := by
    rw [← Measure.map_map hp hf]
    exact hac.map hp
  have hm : Measurable (fun y : Y => b + c • y) :=
    (continuous_const.add (continuous_const.smul continuous_id)).measurable
  have hn : exactLocal (μ.map (P ∘ f)) e := by
    have h := shift_scale he' b hc
    rw [Measure.map_map hm hq] at h
    rw [show P ∘ f = (fun y : Y => b + c • y) ∘ Q from funext he]
    exact h
  haveI := Measure.isProbabilityMeasure_map (μ:=μ) (hp.comp hf).aemeasurable
  exact part (NeZero.ne _) hpart hn hd

end ProductFibres.Slopes
