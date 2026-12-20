import LinearRate.TwoKernel
import LinearRate.TwoScalar

/-! Sharp one-step contraction in rank two. An equality on a positive
crossing event supplies an actual pair realizing equality, even on an
uncountable lattice. -/

noncomputable section

namespace LinearRate.RankTwo

open AnalyticSpectrum.Uncross MeasureTheory Filter

variable {X : Type*} [Lattice X] [OrderTop X] [MeasurableSpace X]
  (μ : ProbabilityMeasure X) (D : Dimension X) (op : Operations X)

theorem point_le {x : X} (hx : x ∈ interiorSet D) : point μ x ≤ internal D μ :=
  measureReal_mono (Set.singleton_subset_iff.mpr hx)

include op in
theorem pair_bound (hd : Measurable D.dim) (h : D.dim ⊤ = 2) {x y : X}
    (hc : (x,y) ∈ crossings X) :
    keep μ x * keep μ y ≤ stepFactor (prob μ) ∧
    (2 - internal D μ - Real.sqrt (prob μ/2)) *
        defect (internal D μ) (point μ x) (point μ y) ≤
      2 * (internal D μ + Real.sqrt (prob μ/2)) *
        (stepFactor (prob μ) - keep μ x * keep μ y) := by
  obtain ⟨hx, hy, _⟩ := data D h hc
  have he (z : X) (hz : z ∈ interiorSet D) :
      keep μ z = 1 - internal D μ + point μ z := by
    rw [keep, degree_eq D op μ hd h hz]
    ring
  rw [he x hx, he y hy]
  exact scalar (internal_le D μ) (point_nonneg μ x) (point_nonneg μ y)
    (point_le μ D hx) (point_le μ D hy) (prob_nonneg μ) (prob_le μ)
    (diagonal_bound D op μ hd h hc)

theorem step_lift (hd : Measurable D.dim) (h : D.dim ⊤ = 2) {M : ℝ}
    (hb : ∀ x y : X, (x,y) ∈ crossings X → keep μ x * keep μ y ≤ M) :
    prob (op.uncross μ) ≤ prob μ * M ∧
    (prob (op.uncross μ) = prob μ * M → 0 < prob μ →
      ∃ x y : X, (x,y) ∈ crossings X ∧ keep μ x * keep μ y = M) := by
  have hm := D.measurable_crossings op hd
  let g := fun z => bit (crossings X) z * M
  have hi : Integrable (bit (crossings X)) (pairLaw μ) := (integrable_const _).indicator hm
  have hg : Integrable g (pairLaw μ) := hi.mul_const M
  have hle (z : X × X) : kernel μ z ≤ g z := by
    by_cases hz : z ∈ crossings X
    · unfold kernel g
      rw [bit, Set.indicator_of_mem hz, one_mul, one_mul, mul_comm]
      exact hb z.1 z.2 hz
    unfold kernel g
    rw [bit, Set.indicator_of_notMem hz, zero_mul, zero_mul, zero_mul]
  have hg' : (∫ z, g z ∂pairLaw μ) = prob μ * M := by
    unfold g
    rw [integral_mul_const, bit_mass hm]
    rfl
  rw [prob_step μ D op hd h, ← hg']
  refine ⟨integral_mono (kernel_integrable μ hm) hg hle, ?_⟩
  intro he hp
  have hae := (integral_eq_iff_of_ae_le (kernel_integrable μ hm) hg
    (Eventually.of_forall hle)).mp he
  by_contra hh
  have hzero : ∀ᵐ z ∂pairLaw μ, z ∉ crossings X := by
    filter_upwards [hae] with z hz
    intro hc
    apply hh
    refine ⟨z.1, z.2, hc, ?_⟩
    unfold kernel g at hz
    rw [bit, Set.indicator_of_mem hc, one_mul, one_mul, mul_comm] at hz
    exact hz
  have hnull : pairLaw μ (crossings X) = 0 := by
    simpa only [ae_iff, not_not, Set.setOf_mem_eq] using hzero
  rw [prob, measureReal_def, hnull, ENNReal.toReal_zero] at hp
  exact lt_irrefl _ hp

theorem sharp_step (hd : Measurable D.dim) (h : D.dim ⊤ = 2) :
    prob (op.uncross μ) ≤ prob μ * stepFactor (prob μ) :=
  (step_lift μ D op hd h (fun _ _ hc => (pair_bound μ D op hd h hc).1)).1

theorem step_necessary (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    (he : prob (op.uncross μ) = prob μ * stepFactor (prob μ)) (hp : 0 < prob μ) :
    twins D μ := by
  obtain ⟨x, y, hc, hk⟩ := (step_lift μ D op hd h
    (fun _ _ hc => (pair_bound μ D op hd h hc).1)).2 he hp
  have hh := (pair_bound μ D op hd h hc).2
  rw [hk, sub_self, mul_zero] at hh
  have hpos : 0 < 2 - internal D μ - Real.sqrt (prob μ/2) := by
    linarith only [internal_le D μ, root_small (prob_le μ)]
  exact ⟨x, y, hc, defect_zero (nonpos_of_mul_nonpos_right hh hpos)⟩

end LinearRate.RankTwo
