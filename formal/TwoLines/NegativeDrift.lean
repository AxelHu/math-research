import TwoLines.MaximalSums

/-!
# A negative mean bounds partial sums above on almost every trajectory

Ergodicity forces almost every trajectory to visit the set of points
at which all future partial sums are nonpositive. Only one visit is
needed.
-/

namespace TwoLines.ErgodicAverage

noncomputable section

open Set MeasureTheory Filter Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
variable {f : X → X} {g : X → ℝ}

def downSet (f : X → X) (g : X → ℝ) :=
  {x | ∀ n : ℕ, birkhoffSum f g n x ≤ 0}

theorem measurable_sum (hf : Measurable f) (hg : Measurable g) (n : ℕ) :
    Measurable (birkhoffSum f g n) := by
  induction n with
  | zero => rw [birkhoffSum_zero']; exact measurable_const
  | succ n ih =>
    change Measurable (fun x => birkhoffSum f g (n+1) x)
    simp_rw [birkhoffSum_succ']
    exact hg.add (ih.comp hf)

theorem measurable_downSet (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet (downSet f g) := by
  rw [downSet, setOf_forall]
  exact MeasurableSet.iInter fun n => measurableSet_le (measurable_sum hf hg n) measurable_const

variable [IsFiniteMeasure μ]

theorem ae_visit (hf : Ergodic f μ) {S : Set X} (hs : MeasurableSet S)
    (hp : ¬ ∀ᵐ x ∂μ, x ∉ S) : ∀ᵐ x ∂μ, ∃ k : ℕ, f^[k] x ∈ S := by
  let W := ⋃ k : ℕ, f^[k] ⁻¹' S
  have hm : MeasurableSet W :=
    MeasurableSet.iUnion fun k => hs.preimage (hf.measurable.iterate k)
  have hw : f ⁻¹' W ⊆ W := by
    intro x hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp (show f x ∈ W from hx)
    exact mem_iUnion.mpr ⟨k+1, hk⟩
  rcases hf.ae_empty_or_univ_of_preimage_ae_le hm.nullMeasurableSet
      (HasSubset.Subset.eventuallyLE hw) with hn | hu
  · exfalso
    apply hp
    filter_upwards [hn] with x hx
    intro h
    exact (Iff.of_eq hx).mp (show x ∈ W from mem_iUnion.mpr ⟨0, h⟩)
  · filter_upwards [hu] with x hx
    have hw' : x ∈ W := (show x ∈ W ↔ x ∈ (univ : Set X) from Iff.of_eq hx).mpr (mem_univ x)
    exact mem_iUnion.mp hw'

theorem ae_bounded_above (hf : Ergodic f μ) (hm : Measurable g) (hg : Integrable g μ)
    (hneg : (∫ x, g x ∂μ) < 0) :
    ∀ᵐ x ∂μ, ∃ B : ℝ, ∀ᶠ n in atTop, birkhoffSum f g n x ≤ B := by
  have hp : ¬ ∀ᵐ x ∂μ, x ∉ downSet f g := by
    intro h
    apply hneg.not_ge
    apply mean_nonneg_of_ae_positive hf.toMeasurePreserving hg
    filter_upwards [h] with x hx
    change ¬ ∀ n, birkhoffSum f g n x ≤ 0 at hx
    push Not at hx
    exact hx
  filter_upwards [ae_visit hf (measurable_downSet hf.measurable hm) hp] with x hx
  obtain ⟨k, hk⟩ := hx
  refine ⟨birkhoffSum f g k x, ?_⟩
  filter_upwards [eventually_ge_atTop k] with n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [birkhoffSum_add]
  exact add_le_of_nonpos_right (hk m)

end
end TwoLines.ErgodicAverage
