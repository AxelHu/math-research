import DependentRotations.WeakNormal

/-!
# Compact-kernel comparison without assumed coset coordinates

The distance on the ambient group can ignore the extra count variables.
Continuity is used on the kernel only. Its restriction need not be given
as the distance field of the topology on the group.
-/

noncomputable section
namespace DependentRotations.Mixing
open MeasureTheory Filter Topology

theorem continuous_of_control {G : Type*} [TopologicalSpace G]
    {d : G → G → ℝ} {f : G → ℝ} {L : ℝ}
    (hc : ∀ y, Continuous fun x => d x y) (h0 : ∀ y, d y y = 0)
    (hl : ∀ x y, ‖f x - f y‖ ≤ d x y * L) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun x => Metric.tendsto_nhds.2 ?_
  intro ε hε
  have ht : Tendsto (fun y => d y x * L) (𝓝 x) (𝓝 (d x x * L)) :=
    ((hc x).mul continuous_const).continuousAt
  have hu : d x x * L < ε := by rwa [h0, zero_mul]
  filter_upwards [ht.eventually (gt_mem_nhds hu)] with y hy
  rw [dist_eq_norm]
  exact (hl y x).trans_lt hy

variable {K α ι : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [MeasurableSpace K] [BorelSpace K] {H : Subgroup K} [H.Normal] [CompactSpace H]
  {μ : Measure H} [IsProbabilityMeasure μ] [μ.IsHaarMeasure] {d : K → K → ℝ}

theorem kernel_test {F : K → ℝ} {L : ℝ}
    (hl : ∀ x g h, d (x*g) (x*h) = d g h)
    (hr : ∀ x g h, d (g*x) (h*x) = d g h)
    (hc : Continuous (fun g : H => d 1 g)) (h0 : d 1 1 = 0)
    (hf : ∀ k, ‖F k‖ ≤ 1)
    (hLip : ∀ k : K, ∀ g h : H, ‖F (k*g.val) - F (k*h.val)‖ ≤ d g h * L) :
    (kernelData H μ d hl hr).Test F L := by
  refine ⟨hf, ?_, hLip⟩
  intro k
  refine continuous_of_control (d := fun g h : H => d g h) ?_ ?_ (hLip k)
  · intro h
    have he : (fun g : H => d g h) = fun g => d 1 (↑(g⁻¹*h) : K) := by
      funext g
      simpa only [inv_mul_cancel, Subgroup.coe_mul, Subgroup.coe_inv] using
        (hl (g.val)⁻¹ g h).symm
    rw [he]
    exact hc.comp (continuous_inv.mul continuous_const)
  · intro h
    simpa only [mul_one, h0] using hl h 1 1

end DependentRotations.Mixing
