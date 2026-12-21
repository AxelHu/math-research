import SharpCritical.Tubes

/-! The analytic input is a rank-zero image estimate in the last output coordinates
at each fixed value of the first block. Integrating over the actual horizontal
range recovers the relative strip width to the power of the horizontal dimension. -/

noncomputable section

namespace SharpCritical

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Topology ENNReal NNReal

variable {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
  {μ : Measure U} {ν : Measure V} [SFinite ν]

theorem volume_of_vertical_sections {S : Set (U × V)} {B : Set U} {c d : ℝ≥0∞}
    (hS : MeasurableSet S) (hB : MeasurableSet B) (hμ : μ B ≤ d)
    (hν : ∀ u, ν (Prod.mk u ⁻¹' S) ≤ c)
    (hsub : ∀ p ∈ S, p.1 ∈ B) :
    μ.prod ν S ≤ c * d := by
  rw [Measure.prod_apply hS]
  calc
    _ ≤ ∫⁻ u, B.indicator (fun _ => c) u ∂μ := by
      apply lintegral_mono
      intro u
      by_cases hu : u ∈ B
      · rw [indicator_of_mem hu]
        exact hν u
      · have he : Prod.mk u ⁻¹' S = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          exact fun v hv => hu (hsub (u, v) hv)
        simp only [indicator_of_notMem hu, he, measure_empty, le_refl]
    _ = c * μ B := by rw [lintegral_indicator hB, setLIntegral_const]
    _ ≤ c * d := mul_le_mul_right hμ _

variable {X : Type*} [NormedAddCommGroup X] [NormedAddCommGroup U] [BorelSpace U]
  [TopologicalSpace V] [T2Space V] [BorelSpace V]
  [SecondCountableTopology V] {K : Set X} {F : X → U × V}
  {A B D : ℝ} {r : ℕ}

/-- The rank-zero covering estimate, supplied for the vertical section of a
source ball at fixed horizontal output. No bound on its position is needed. -/
def VerticalBound (ν : Measure V) (K : Set X) (F : X → U × V)
    (A D : ℝ) (r : ℕ) : Prop :=
  ∀ x ∈ K, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ u,
    ν (Prod.mk u ⁻¹' (F '' (K ∩ closedBall x h))) ≤ ENNReal.ofReal (A * h ^ (D - r))

theorem horizontal_of_vertical (hc : ContinuousOn F K)
    (hvert : VerticalBound ν K F A D r) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hbase : ∀ b (u : ℝ), 0 < u → μ (closedBall b u) ≤ ENNReal.ofReal (B * u ^ r)) :
    HorizontalBound (μ.prod ν) K F (Prod.fst ∘ F) (A * B) D r := by
  intro x hx
  have hpos : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h := self_mem_nhdsWithin
  filter_upwards [hvert x hx, hpos] with h hv hh
  intro S hSc hSK hball δ hδ b hb
  have hsub : ∀ p ∈ F '' S, p.1 ∈ closedBall b (δ * h) := by
    rintro _ ⟨z, hz, rfl⟩
    exact hb hz
  have hsect : ∀ u, ν (Prod.mk u ⁻¹' (F '' S)) ≤ ENNReal.ofReal (A * h ^ (D - r)) := by
    intro u
    have hs : S ⊆ K ∩ closedBall x h := subset_inter hSK hball
    exact (measure_mono (preimage_mono (image_mono hs))).trans (hv u)
  have hvol := volume_of_vertical_sections
    (hSc.image_of_continuousOn (hc.mono hSK)).measurableSet
    measurableSet_closedBall (hbase b _ (mul_pos hδ hh)) hsect hsub
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hvol
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)] at hreal
  refine hreal.trans_eq ?_
  rw [mul_pow]
  calc
    A * h ^ (D - r) * (B * (δ ^ r * h ^ r)) =
        A * B * δ ^ r * (h ^ (D - r) * h ^ (r : ℝ)) := by
      rw [Real.rpow_natCast]
      ring
    _ = _ := by rw [← Real.rpow_add hh, sub_add_cancel]

end SharpCritical
