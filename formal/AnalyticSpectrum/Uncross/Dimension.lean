import AnalyticSpectrum.Uncross.Pair

/-! Strict growth of the squared modular rank detects every crossing.
The support argument uses closedness of the order, not continuity of the
lattice operations. -/

noncomputable section

namespace AnalyticSpectrum.Uncross

open MeasureTheory Topology Filter

variable {X : Type*} [Lattice X]

structure Dimension (X : Type*) [Lattice X] where
  dim : X → ℕ
  strict : StrictMono dim
  modular : ∀ x y, dim (x ⊓ y) + dim (x ⊔ y) = dim x + dim y

/-- A support criterion useful even before proving that the support is finite. -/
def Ordered (s : Set X) : Prop := ∀ x ∈ s, ∀ y ∈ s, x ≤ y ∨ y ≤ x

namespace Dimension

variable (D : Dimension X)

def score (x : X) : ℝ := (D.dim x : ℝ) ^ 2

def gain (z : X × X) : ℝ :=
  ((D.dim z.1 : ℝ) - D.dim (z.1 ⊓ z.2)) * ((D.dim z.2 : ℝ) - D.dim (z.1 ⊓ z.2))

theorem change_score (z : X × X) : change D.score z = 2 * D.gain z := by
  have h : (D.dim (z.1 ⊓ z.2) : ℝ) + D.dim (z.1 ⊔ z.2) = D.dim z.1 + (D.dim z.2 : ℝ) := by
    exact_mod_cast D.modular z.1 z.2
  have h' : (D.dim (z.1 ⊔ z.2) : ℝ) =
      D.dim z.1 + (D.dim z.2 : ℝ) - D.dim (z.1 ⊓ z.2) := by linarith
  unfold change score gain
  rw [h']
  ring

theorem gain_nonneg : 0 ≤ D.gain := by
  intro z
  exact mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (D.strict.monotone inf_le_left)))
    (sub_nonneg.mpr (Nat.cast_le.mpr (D.strict.monotone inf_le_right)))

theorem gain_zero_iff (z : X × X) : D.gain z = 0 ↔ z.1 ≤ z.2 ∨ z.2 ≤ z.1 := by
  constructor
  · contrapose!
    rintro ⟨h₁, h₂⟩
    have h₃ : z.1 ⊓ z.2 < z.1 :=
      lt_of_le_of_ne inf_le_left fun h => h₁ (inf_eq_left.mp h)
    have h₄ : z.1 ⊓ z.2 < z.2 :=
      lt_of_le_of_ne inf_le_right fun h => h₂ (inf_eq_right.mp h)
    exact (mul_pos (sub_pos.mpr (Nat.cast_lt.mpr (D.strict h₃)))
      (sub_pos.mpr (Nat.cast_lt.mpr (D.strict h₄))) : 0 < D.gain z).ne'
  · rintro (h | h)
    · simp [gain, inf_eq_left.mpr h]
    · simp [gain, inf_eq_right.mpr h]

variable [MeasurableSpace X] (op : Operations X) (μ : ProbabilityMeasure X)

theorem expected_gain (ht : Test D.score) :
    Integrable D.gain ((μ : Measure X).prod (μ : Measure X)) ∧
    (∫ z, D.gain z ∂(μ : Measure X).prod (μ : Measure X)) =
      (∫ x, D.score x ∂(op.uncross μ : Measure X)) - ∫ x, D.score x ∂(μ : Measure X) := by
  obtain ⟨hi, he⟩ := op.change_formula μ ht
  have h : D.gain = fun z => (1 / 2 : ℝ) * change D.score z := by
    funext z
    rw [D.change_score]
    ring
  rw [h]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul, he]
  ring

theorem comparable_ae (ht : Test D.score)
    (hm : (∫ x, D.score x ∂(op.uncross μ : Measure X)) ≤ ∫ x, D.score x ∂(μ : Measure X)) :
    ∀ᵐ z ∂(μ : Measure X).prod (μ : Measure X), z.1 ≤ z.2 ∨ z.2 ≤ z.1 := by
  obtain ⟨hi, he⟩ := D.expected_gain op μ ht
  have hz := le_antisymm (he.trans_le (sub_nonpos.mpr hm)) (integral_nonneg D.gain_nonneg)
  filter_upwards [(integral_eq_zero_iff_of_nonneg D.gain_nonneg hi).mp hz] with z h
  exact (D.gain_zero_iff z).mp h

end Dimension

section Support

variable [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X}

omit [Lattice X] in
theorem pair_mem_support [SFinite μ] {x y : X} (hx : x ∈ μ.support) (hy : y ∈ μ.support) :
    (x, y) ∈ (μ.prod μ).support := by
  rw [Measure.mem_support_iff_forall]
  intro U hU
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hU
  obtain ⟨s, hs, t, ht, hst⟩ := hU
  apply lt_of_lt_of_le _ (measure_mono hst)
  rw [Measure.prod_prod]
  exact pos_iff_ne_zero.mpr (mul_ne_zero
    ((Measure.mem_support_iff_forall x).mp hx s hs).ne'
    ((Measure.mem_support_iff_forall y).mp hy t ht).ne')

theorem support_ordered [SFinite μ] [OrderClosedTopology X]
    (h : ∀ᵐ z ∂μ.prod μ, z.1 ≤ z.2 ∨ z.2 ≤ z.1) : Ordered μ.support := by
  have hc : IsClosed {z : X × X | z.1 ≤ z.2 ∨ z.2 ≤ z.1} :=
    (isClosed_le continuous_fst continuous_snd).union (isClosed_le continuous_snd continuous_fst)
  intro x hx y hy
  exact Measure.support_subset_of_isClosed hc h (pair_mem_support hx hy)

end Support

end AnalyticSpectrum.Uncross
