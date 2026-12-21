import SharpCritical.Returns

/-! A large separated subset of one projection fibre is enough to obstruct
a small-tube estimate. This is used for a planar subsystem of dimension t. -/

noncomputable section

namespace SharpCritical

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Topology ENNReal NNReal

variable {X U ι : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace U] {P : Measure X} [IsFiniteMeasure P]
  {E : Set X} {J : ι → X → U} {D t a c : ℝ}

/-- At arbitrarily small scales one fibre contains a packing of the stated size. -/
def FibrePacking (E : Set X) (J : ι → X → U) (t a : ℝ) : Prop :=
  ∃ᶠ δ in 𝓝[>] (0 : ℝ), ∃ i z, ∃ S : Finset X,
    a ≤ (S.card : ℝ) * δ ^ t ∧
    (∀ x ∈ S, x ∈ E ∧ J i x = z) ∧
    ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 * δ < dist x y

theorem heavy_tubes_of_packing (hE : MeasurableSet E)
    (hJ : ∀ i x y, dist (J i x) (J i y) ≤ dist x y)
    (hlo : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x ∈ E, c * δ ^ D ≤ P.real (E ∩ closedBall x δ))
    (hc : 0 < c) (hpack : FibrePacking E J t a) :
    ∃ᶠ δ in 𝓝[>] (0 : ℝ), ∃ i z,
      a * c * δ ^ (D - t) ≤ P.real (E ∩ J i ⁻¹' closedBall z δ) := by
  have hpos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  apply (hpack.and_eventually (hlo.and hpos)).mono
  rintro δ ⟨⟨i, z, S, hsize, hplane, hsep⟩, hmass, hd⟩
  refine ⟨i, z, ?_⟩
  let B := fun x => E ∩ closedBall x δ
  have hdis : (↑S : Set X).PairwiseDisjoint B := by
    intro x hx y hy hne
    apply Set.disjoint_left.mpr
    intro w hw hw'
    have h1 : dist w x ≤ δ := mem_closedBall.mp hw.2
    have h2 : dist w y ≤ δ := mem_closedBall.mp hw'.2
    have ht := dist_triangle x w y
    rw [dist_comm x w] at ht
    exact (hsep x hx y hy hne).not_ge (by linarith)
  have hsub : (⋃ x ∈ S, B x) ⊆ E ∩ J i ⁻¹' closedBall z δ := by
    intro w hw
    obtain ⟨x, hx, h⟩ := mem_iUnion₂.mp hw
    refine ⟨h.1, mem_closedBall.mpr ?_⟩
    change dist (J i w) z ≤ δ
    rw [← (hplane x hx).2]
    exact (hJ i w x).trans (mem_closedBall.mp h.2)
  calc
    _ ≤ (S.card : ℝ) * δ ^ t * c * δ ^ (D - t) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsize hc.le)
        (Real.rpow_pos_of_pos hd _).le
    _ = (S.card : ℝ) * (c * δ ^ D) := by
      rw [show (S.card : ℝ) * δ ^ t * c * δ ^ (D - t) =
          S.card * (c * (δ ^ t * δ ^ (D - t))) by ring,
        ← Real.rpow_add hd, add_sub_cancel]
    _ = ∑ _x ∈ S, c * δ ^ D := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ S, P.real (B x) := Finset.sum_le_sum (fun x hx => hmass x (hplane x hx).1)
    _ = P.real (⋃ x ∈ S, B x) :=
      (measureReal_biUnion_finset hdis (fun _ _ => hE.inter measurableSet_closedBall)).symm
    _ ≤ _ := measureReal_mono hsub

end SharpCritical
