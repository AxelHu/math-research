import SpectralSampling.Doubling

/-!
# Square integrable complex signals

The elementary estimates are stated on finite measures, including
restrictions that are not themselves probability measures.
-/

namespace SpectralSampling
noncomputable section
open MeasureTheory Filter
open scoped ComplexConjugate Topology

structure Square (μ : Measure ℝ) (f : ℝ → ℂ) : Prop where
  meas : Measurable f
  sq : Integrable (fun x => ‖f x‖^2) μ

namespace Square

variable {μ : Measure ℝ} {f g : ℝ → ℂ}

theorem restrict (hf : Square μ f) (B : Set ℝ) : Square (μ.restrict B) f :=
  ⟨hf.meas,hf.sq.restrict⟩

theorem iterate (hf : Square μ f) (h : MeasurePreserving twice μ μ) (r : ℕ) :
    Square μ (fun x => f (twice^[r] x)) :=
  ⟨hf.meas.comp (h.iterate r).measurable,
    (h.iterate r).integrable_comp_of_integrable hf.sq⟩

theorem add (hf : Square μ f) (hg : Square μ g) : Square μ (fun x => f x + g x) := by
  have hm := hf.meas.add hg.meas
  refine ⟨hm, ((hf.sq.add hg.sq).const_mul 2).mono'
    (hm.norm.pow_const 2).aestronglyMeasurable ?_⟩
  filter_upwards with x
  simp only [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [norm_add_le (f x) (g x), norm_nonneg (f x+g x), sq_nonneg (‖f x‖ - ‖g x‖)]

theorem sub (hf : Square μ f) (hg : Square μ g) : Square μ (fun x => f x - g x) := by
  have hm := hf.meas.sub hg.meas
  refine ⟨hm, ((hf.sq.add hg.sq).const_mul 2).mono'
    (hm.norm.pow_const 2).aestronglyMeasurable ?_⟩
  filter_upwards with x
  simp only [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [norm_sub_le (f x) (g x), norm_nonneg (f x-g x), sq_nonneg (‖f x‖ - ‖g x‖)]

theorem pair (hf : Square μ f) (hg : Square μ g) :
    Integrable (fun x => f x * conj (g x)) μ := by
  have hm := hf.meas.mul (Complex.continuous_conj.measurable.comp hg.meas)
  refine (hf.sq.add hg.sq).mono' hm.aestronglyMeasurable ?_
  filter_upwards with x
  simp only [norm_mul, Complex.norm_conj, Pi.add_apply]
  nlinarith [sq_nonneg (‖f x‖ - ‖g x‖)]

theorem sum {u : ℕ → ℝ → ℂ} (hu : ∀ i, Square μ (u i)) (m : ℕ) :
    Square μ (fun x => ∑ i ∈ Finset.range m, u i x) := by
  induction m with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]
            exact ⟨measurable_const, by simp⟩
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    exact ih.add (hu n)

variable [IsFiniteMeasure μ]

theorem of_bound (hm : Measurable f) {C : ℝ} (hb : ∀ x, ‖f x‖ ≤ C) : Square μ f := by
  refine ⟨hm, bounded_integrable (hm.norm.pow_const 2) (C := C^2) ?_⟩
  intro x
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hb x) _

theorem integrable (hf : Square μ f) : Integrable f μ := by
  refine (hf.sq.add (integrable_const (1:ℝ))).mono' hf.meas.aestronglyMeasurable ?_
  filter_upwards with x
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖f x‖-1)]

theorem l1_sq (hf : Square μ f) :
    (∫ x, ‖f x‖ ∂μ)^2 ≤ (μ.real Set.univ + 1) * ∫ x, ‖f x‖^2 ∂μ := by
  let a := ∫ x, ‖f x‖ ∂μ
  let b := μ.real Set.univ + 1
  have hb : 0 < b := by unfold b; positivity
  have h := integral_mono (hf.integrable.norm.const_mul (2*a*b))
    ((integrable_const (a^2)).add (hf.sq.const_mul (b^2))) (by
      intro x
      simp only [Pi.add_apply]
      nlinarith [sq_nonneg (a - b*‖f x‖)])
  simp only [Pi.add_apply] at h
  rw [integral_const_mul, integral_add (integrable_const _) (hf.sq.const_mul _),
      integral_const, integral_const_mul, smul_eq_mul] at h
  change 2*a*b*a ≤ μ.real Set.univ*a^2 + b^2*(∫ x, ‖f x‖^2 ∂μ) at h
  apply le_of_mul_le_mul_left _ hb
  change b*a^2 ≤ b*(b*(∫ x, ‖f x‖^2 ∂μ))
  rw [show μ.real Set.univ = b - 1 by unfold b; ring] at h
  linarith [sq_nonneg a]

end Square

/-- Squared L² convergence implies L¹ convergence on every fixed restriction. -/
theorem l1_tends_zero {μ : Measure ℝ} [IsFiniteMeasure μ] {u : ℕ → ℝ → ℂ}
    (hu : ∀ i, Square μ (u i))
    (he : Tendsto (fun i => ∫ x, ‖u i x‖^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun i => ∫ x, ‖u i x‖ ∂μ) atTop (𝓝 0) := by
  have h := he.const_mul (μ.real Set.univ + 1)
  rw [mul_zero] at h
  have hsq := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun m => sq_nonneg (∫ x, ‖u m x‖ ∂μ)) (fun m => (hu m).l1_sq)
  have hs := (Real.continuous_sqrt.tendsto (0:ℝ)).comp hsq
  simpa only [Function.comp_def, Real.sqrt_zero, fun i => Real.sqrt_sq
    (show 0 ≤ ∫ x, ‖u i x‖ ∂μ from integral_nonneg (fun x => norm_nonneg _))] using hs

end
end SpectralSampling
