import DependentRotations.WeakCosetTest

/-!
# Realization at all inverse labels

Projection after translating is identified almost everywhere on the
entire identity coset. Its value at the identity itself is a property of
the specified continuous representative.
-/

noncomputable section
namespace DependentRotations.Mixing.CosetData
open MeasureTheory

variable {I G K U : Type*} [Group I] [Group G] [Group K] [DecidableEq I]
  [MeasurableSpace G] [MeasurableMul G] [TopologicalSpace G]
  [BorelSpace G] [CompactSpace G] {μ : Measure G} [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] {d : G → G → ℝ} {c : CosetData K I μ d}
  {F : K → ℝ} {s : Finset I} {L B : ℝ}

theorem Test.adjoint_rep (h : c.Test F L) (k : K) (hk : c.label k⁻¹ ∈ s) :
    ⇑(FiberFlow.project μ (1:I) ((c.flow.op k).symm (bundle μ s h.sections))) =ᵐ[μ]
      fun g => c.inverseTest F k g - ∫ y, c.inverseTest F k y ∂μ := by
  let i := c.label k⁻¹
  have hi : c.flow.index k⁻¹ 1 = i := one_mul _
  have hm := c.flow.mp k⁻¹ 1
  have he : ∫ y, c.inverseTest F k y ∂μ = ∫ y, h.sections i y ∂μ := by
    simp only [← h.inverse_eq]
    exact preserving_mean hm (compact_integrable (h.sections i).continuous)
  refine (c.flow.pull_ae k⁻¹ (bundle μ s h.sections) 1).trans ?_
  rw [hi, bundle_self _ i hk]
  have hz : ⇑(intoL2 μ (centeredTest μ (h.sections i))) =ᵐ[μ] ⇑(centeredTest μ (h.sections i)) :=
    ContinuousMap.coeFn_toLp μ _
  refine (hm.quasiMeasurePreserving.ae_eq hz).trans ?_
  apply Filter.Eventually.of_forall
  intro g
  change h.sections i (c.fiber k⁻¹ 1 g) - (∫ y, h.sections i y ∂μ) = _
  rw [he, h.inverse_eq]

variable [ContinuousMul G]

theorem Test.realized (h : c.Test F L) (p : U → K) (hs : ∀ u, c.label (p u)⁻¹ ∈ s)
    (hn : ∀ g, 0 ≤ d 1 g) (hi : ∀ x g g', d (x*g) (x*g') = d g g')
    (hL : 0 ≤ L) (hB : L ≤ B) (hnorm : s.card * (2:ℝ) ≤ B)
    (hlip : s.card * L ≤ B) :
    Realized c.right d (c.flow.op ∘ p) (FiberFlow.project μ (1:I))
      (fun u => c.inverseTest F (p u)) B := by
  refine ⟨?_, bundle μ s h.sections, s.card * L, ?_, by positivity, hlip, ?_, ?_⟩
  · intro u g
    exact (h.lip_inverse hL (p u) 1 g).trans (mul_le_mul_of_nonneg_left hB (hn g))
  · exact (bundle_bound s (fun i _ => h.bound_section i)).trans hnorm
  · exact c.centered_bundle hi s (fun i _ => h.lip_section i)
  · exact fun u => h.adjoint_rep (p u) (hs u)

end DependentRotations.Mixing.CosetData
