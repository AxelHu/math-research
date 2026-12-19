import CriticalTubes.Energy

noncomputable section

open MeasureTheory Real Filter Topology

namespace CriticalTubes

variable {ι Ω : Type*}

variable [MeasurableSpace Ω] {μ : Measure Ω} {s : Finset ι}
  {Y : ι → Ω → ℝ} {M : Ω → ℝ} {γ : ι → ℝ} {c C : ℝ}

/-- Only integrals of pairwise minima are needed. Any integrable common
envelope, in particular the winner of a measurable assignment, qualifies. -/
theorem integrated_energy (hy : ∀ i ∈ s, Integrable (Y i) μ)
    (hy₀ : ∀ i ∈ s, ∀ x, 0 ≤ Y i x)
    (hm : Integrable M μ) (hm₀ : ∀ x, 0 ≤ M x) (hdom : ∀ i ∈ s, ∀ x, Y i x ≤ M x)
    (hc : 0 ≤ c) (hC : 0 < C) (hl : ∀ i ∈ s, c * γ i ≤ ∫ x, Y i x ∂μ)
    (hb : (∑ i ∈ s, ∑ j ∈ s, ∫ x, min (Y i x) (Y j x) ∂μ) ≤ C * ∑ i ∈ s, γ i) :
    c ^ 2 / C * (∑ i ∈ s, γ i) ≤ ∫ x, M x ∂μ := by
  have hS : c * (∑ i ∈ s, γ i) ≤ ∑ i ∈ s, ∫ x, Y i x ∂μ := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hl
  apply energy_bound hc hC hS hb
  intro t
  have hint (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) :
      Integrable (fun x => min (Y i x) (Y j x)) μ :=
    (hy i hi).inf (hy j hj)
  have hrow (i : ι) (hi : i ∈ s) :
      Integrable (fun x => ∑ j ∈ s, min (Y i x) (Y j x)) μ :=
    integrable_finset_sum s (f := fun j x => min (Y i x) (Y j x)) (hint i hi)
  have ht := (integrable_finset_sum s (f := fun i x => ∑ j ∈ s, min (Y i x) (Y j x))
    hrow).const_mul (t ^ 2)
  have he := integral_mono ((integrable_finset_sum s hy).const_mul (2 * t))
    (hm.add ht) (fun x => pointwise_energy s (fun i => Y i x) (hm₀ x)
      (fun i hi => hy₀ i hi x) (fun i hi => hdom i hi x) t)
  simp only [Pi.add_apply] at he
  rw [integral_const_mul, integral_finset_sum s hy, integral_add hm ht,
    integral_const_mul, integral_finset_sum s (f := fun i x =>
      ∑ j ∈ s, min (Y i x) (Y j x)) hrow] at he
  apply he.trans
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply Finset.sum_le_sum
  intro i hi
  exact (integral_finset_sum s (f := fun j x => min (Y i x) (Y j x)) (hint i hi)).le

omit [MeasurableSpace Ω] in
theorem kernel_bound {O K : ι → ι → ℝ} {u v D : ℝ}
    (hg : ∀ i ∈ s, 0 ≤ γ i) (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u + v = 1)
    (hr : ∀ i ∈ s, ∑ j ∈ s, K i j ≤ D) (hc : ∀ j ∈ s, ∑ i ∈ s, K i j ≤ D)
    (ho : ∀ i ∈ s, ∀ j ∈ s, O i j ≤ K i j * (u * γ i + v * γ j)) :
    (∑ i ∈ s, ∑ j ∈ s, O i j) ≤ D * ∑ i ∈ s, γ i := by
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, (K i j * (u * γ i) + K i j * (v * γ j)) := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      exact (ho i hi j hj).trans_eq (mul_add _ _ _)
    _ = (∑ i ∈ s, (∑ j ∈ s, K i j) * (u * γ i)) +
        ∑ j ∈ s, (∑ i ∈ s, K i j) * (v * γ j) := by
      simp_rw [Finset.sum_add_distrib, Finset.sum_mul]
      rw [Finset.sum_comm (f := fun i j => K i j * (v * γ j))]
    _ ≤ (∑ i ∈ s, D * (u * γ i)) + ∑ j ∈ s, D * (v * γ j) :=
      add_le_add (Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_right (hr i hi) (mul_nonneg hu (hg i hi)))
        (Finset.sum_le_sum fun j hj =>
          mul_le_mul_of_nonneg_right (hc j hj) (mul_nonneg hv (hg j hj)))
    _ = _ := by
      simp_rw [← Finset.mul_sum]
      rw [← mul_add, ← add_mul, h, one_mul]

end CriticalTubes
