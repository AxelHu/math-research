import LinearRate.TwoWindow

/-! Finite internal supports, including finite supports inside an
infinite lattice. The variance gives the exact one-step remainder. -/

noncomputable section

namespace LinearRate.RankTwo

open AnalyticSpectrum.Uncross MeasureTheory Finset

variable {X : Type*} [Lattice X] [OrderTop X] [MeasurableSpace X]
  (μ : ProbabilityMeasure X) (D : Dimension X) (op : Operations X)

def supportedInside (S : Finset X) : Prop :=
  (S : Set X) ⊆ interiorSet D ∧ internal D μ = ∑ x ∈ S, point μ x

def flatInside (S : Finset X) : Prop :=
  internal D μ = 1 ∧ ∀ x ∈ S, point μ x = 1 / (S.card : ℝ)

variable {S : Finset X}

include op in
theorem omitted_mass (hd : Measurable D.dim) (hs : (S : Set X) ⊆ interiorSet D) :
    (μ : Measure X).real (interiorSet D \ (S : Set X)) =
      internal D μ - ∑ x ∈ S, point μ x := by
  haveI := D.measurable_singletons (D.measurable_crossings op hd) hd
  rw [measureReal_diff hs S.measurableSet, ← sum_measureReal_singleton]
  rfl

include op in
theorem entire_support (hd : Measurable D.dim) (hs : (S : Set X) = interiorSet D) :
    supportedInside μ D S := by
  refine ⟨hs.subset,?_⟩
  have hz := omitted_mass μ D op hd hs.subset
  rw [hs, Set.diff_self, measureReal_empty] at hz
  exact sub_eq_zero.mp hz.symm

theorem supported_step (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    (hs : supportedInside μ D S) : supportedInside (op.uncross μ) D S := by
  haveI := D.measurable_singletons (D.measurable_crossings op hd) hd
  let U := interiorSet D \ (S : Set X)
  have hm := D.measurable_crossings op hd
  have hu : MeasurableSet U := (interior_measurable D hd).diff S.measurableSet
  have hi : Integrable (bit U) (μ : Measure X) := (integrable_const _).indicator hu
  have ho (z : X) (hz : z ∉ interiorSet D) : bit U z = 0 :=
    Set.indicator_of_notMem (show z ∉ U from fun hh => hz hh.1) _
  have he := density μ D op hd h (bit U) (measurable_const.indicator hu)
    (bit_nonneg _) (bit_le _) ho
  have hg : Integrable (fun z => bit U z * keep μ z) (μ : Measure X) :=
    bounded_integrable ((measurable_const.indicator hu).mul (keep_measurable μ hm))
      (fun _ => mul_nonneg (bit_nonneg _ _) (keep_nonneg μ _))
      (fun _ => mul_le_one₀ (bit_le _ _) (keep_nonneg μ _) (keep_le μ _)) _
  have hb := integral_mono hg hi (fun z => mul_le_of_le_one_right (bit_nonneg U z) (keep_le μ z))
  rw [← he,bit_mass hu,bit_mass hu] at hb
  have hz := le_antisymm hb (show (μ : Measure X).real U ≤ (op.uncross μ : Measure X).real U from by
    rw [show (μ : Measure X).real U = 0 from
      (omitted_mass μ D op hd hs.1).trans (sub_eq_zero.mpr hs.2)]
    exact ENNReal.toReal_nonneg)
  unfold U at hz
  rw [omitted_mass _ D op hd hs.1, omitted_mass μ D op hd hs.1, hs.2, sub_self] at hz
  exact ⟨hs.1, sub_eq_zero.mp hz⟩

theorem supported_iterate (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    (hs : supportedInside μ D S) (n : ℕ) : supportedInside (op.iterate μ n) D S := by
  induction n with
  | zero => exact hs
  | succ n ih =>
    rw [op.iterate_succ]
    exact supported_step _ D op hd h ih

include op in
theorem finite_diagonal (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    (hs : supportedInside μ D S) :
    prob μ = internal D μ ^ 2 - ∑ x ∈ S, point μ x ^ 2 := by
  have he := (supported_step μ D op hd h hs).2
  rw [internal_step μ D op hd h, sum_congr rfl
    (fun x hx => point_step μ D op hd h (hs.1 hx))] at he
  simp_rw [mul_add, ← sq] at he
  rw [sum_add_distrib, ← sum_mul, ← hs.2] at he
  linarith only [he]

include op in
theorem finite_variance (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    (hs : supportedInside μ D S) (hn : 0 < S.card) :
    (1 - 1/(S.card : ℝ)) * internal D μ ^ 2 - prob μ =
      ∑ x ∈ S, (point μ x - internal D μ / S.card)^2 := by
  have hp : (S.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  rw [finite_diagonal μ D op hd h hs]
  simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
    ← hs.2, sum_const, nsmul_eq_mul]
  field_simp
  ring

end LinearRate.RankTwo
