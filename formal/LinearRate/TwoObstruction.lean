import LinearRate.TwoVariation

/-! Equality can first appear at step one when the whole initial law is
internal. A diffuse part is then erased in one step. We distinguish the
positive atoms without assuming a countable ambient space. -/

noncomputable section

namespace LinearRate.RankTwo

open AnalyticSpectrum.Uncross MeasureTheory

variable {X : Type*} [Lattice X] [MeasurableSpace X] (μ : ProbabilityMeasure X)

/-- No two crossing points both carry positive mass. -/
def thinAtoms : Prop :=
  ∀ x y : X, (x,y) ∈ crossings X → point μ x = 0 ∨ point μ y = 0

variable [OrderTop X] (D : Dimension X) (op : Operations X)

/-- Exactly two equal positive internal atoms, allowing diffuse mass. -/
def atomicPair : Prop :=
  ∃ x y : X, (x,y) ∈ crossings X ∧ 0 < point μ x ∧ point μ x = point μ y ∧
    ∀ z ∈ interiorSet D, z ≠ x → z ≠ y → point μ z = 0

theorem point_step_zero (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    {x : X} (hx : x ∈ interiorSet D) :
    point (op.uncross μ) x = 0 ↔ point μ x = 0 := by
  rw [point_step μ D op hd h hx]
  constructor
  · intro he
    rcases mul_eq_zero.mp he with hz | hz
    · exact hz
    linarith only [hz, point_nonneg μ x, internal_le D μ]
  intro he
  rw [he, zero_mul]

theorem point_step_eq (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    {x y : X} (hx : x ∈ interiorSet D) (hy : y ∈ interiorSet D) :
    point (op.uncross μ) x = point (op.uncross μ) y ↔ point μ x = point μ y := by
  rw [point_step μ D op hd h hx, point_step μ D op hd h hy]
  constructor
  · intro he
    have hf : (point μ x - point μ y) *
        (1 - internal D μ + point μ x + point μ y) = 0 := by
      linarith only [he]
    rcases mul_eq_zero.mp hf with hz | hz
    · exact sub_eq_zero.mp hz
    linarith only [hz, point_nonneg μ x, point_nonneg μ y, internal_le D μ]
  intro he
  rw [he]

theorem prob_floor (hd : Measurable D.dim) (h : D.dim ⊤ = 2) :
    prob μ * (1 - internal D μ)^2 ≤ prob (op.uncross μ) := by
  have hm := D.measurable_crossings op hd
  have hi : Integrable (bit (crossings X)) (pairLaw μ) := (integrable_const _).indicator hm
  have hl (z : X) (hz : z ∈ interiorSet D) : 1 - internal D μ ≤ keep μ z := by
    rw [keep, degree_eq D op μ hd h hz]
    linarith only [point_nonneg μ z]
  rw [prob_step μ D op hd h, prob, ← bit_mass hm, ← integral_mul_const]
  refine integral_mono (hi.mul_const _) (kernel_integrable μ hm) ?_
  rintro ⟨x,y⟩
  change bit (crossings X) (x,y) * (1 - internal D μ)^2 ≤ kernel μ (x,y)
  by_cases hc : (x,y) ∈ crossings X
  · obtain ⟨hx,hy,_⟩ := data D h hc
    rw [kernel, bit, Set.indicator_of_mem hc, one_mul, one_mul, sq]
    exact mul_le_mul (hl y hy) (hl x hx) (sub_nonneg.mpr (internal_le D μ)) (keep_nonneg μ y)
  rw [kernel, bit, Set.indicator_of_notMem hc, zero_mul, zero_mul, zero_mul]

include op in
theorem prob_full_zero (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    (hr : internal D μ = 1) : prob (op.uncross μ) = 0 ↔ thinAtoms μ := by
  have hm := D.measurable_crossings op hd
  constructor
  · intro hz x y hc
    obtain ⟨hx,hy,_⟩ := data D h hc
    have hl := pair_lower D (op.uncross μ) hm hd hc
    rw [hz, mul_assoc] at hl
    have he := le_antisymm (nonpos_of_mul_nonpos_right hl (by norm_num : (0:ℝ) < 2))
      (mul_nonneg (point_nonneg _ _) (point_nonneg _ _))
    rw [mul_eq_zero, point_step_zero μ D op hd h hx, point_step_zero μ D op hd h hy] at he
    exact he
  intro ht
  have he (z : X × X) : kernel μ z = 0 := by
    rcases z with ⟨x,y⟩
    by_cases hc : (x,y) ∈ crossings X
    · obtain ⟨hx,hy,_⟩ := data D h hc
      change bit (crossings X) (x,y) * keep μ y * keep μ x = 0
      rw [keep, keep, degree_eq D op μ hd h hy, degree_eq D op μ hd h hx, hr]
      rcases ht x y hc with hx' | hy'
      · rw [hx', sub_zero, sub_self, mul_zero]
      rw [hy', sub_zero, sub_self, mul_zero, zero_mul]
    rw [kernel, bit, Set.indicator_of_notMem hc, zero_mul, zero_mul]
  rw [prob_step μ D op hd h]
  simp_rw [he]
  exact integral_zero (X × X) ℝ

end LinearRate.RankTwo
