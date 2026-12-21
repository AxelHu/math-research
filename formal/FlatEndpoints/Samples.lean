import FlatEndpoints.Circle
import FlatEndpoints.Transform

/-! Integer zeros of the Fourier transform of a probability in a proper arc. -/

noncomputable section

open Real Filter Topology Set MeasureTheory Metric

namespace FlatEndpoints

theorem sample_zeros {μ : Measure ℝ} [IsProbabilityMeasure μ] {b R : ℝ}
    (hb : 0 ≤ b) (hs : ∀ᵐ x ∂μ, 2 * |x| ≤ b) (hR : 0 < R)
    (A : Finset ℕ) (hz : ∀ n ∈ A, 0 < n ∧ (n : ℝ) ≤ R ∧ transform μ n = 0) :
    ∑ n ∈ A, log (R / n) ≤ b * R := by
  classical
  let f : ℕ → ℂ := fun n ↦ n
  let g : ℕ → ℂ := fun n ↦ -(n : ℂ)
  have hf : Function.Injective f := fun i j h ↦ Nat.cast_injective (R := ℂ) h
  have hg : Function.Injective g := fun i j h ↦ hf (neg_injective h)
  have hd : Disjoint (A.image f) (A.image g) := by
    rw [Finset.disjoint_left]
    intro x hxf hxg
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hxf
    obtain ⟨m, _, he⟩ := Finset.mem_image.mp hxg
    have hr := congrArg Complex.re he
    simp [f, g] at hr
    exact (hz n hn).1.ne' hr.2
  have hZ : ∀ z ∈ (A.image f ∪ A.image g), ‖z‖ ≤ R ∧ transform μ z = 0 := by
    intro z hz'
    rcases Finset.mem_union.mp hz' with h | h
    · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp h
      simpa [f] using (hz n hn).2
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp h
    refine ⟨by simpa [g] using (hz n hn).2.1, ?_⟩
    have ht := transform_neg_real μ (n : ℝ)
    simpa [g, (hz n hn).2.2] using ht
  have h := jensen_type (analytic_transform hb hs) (transform_zero μ) hR hb
    (transform_bound hs) _ hZ
  rw [Finset.sum_union hd, Finset.sum_image hf.injOn, Finset.sum_image hg.injOn] at h
  simp only [f, g, norm_neg, Complex.norm_natCast] at h
  linarith

end FlatEndpoints
