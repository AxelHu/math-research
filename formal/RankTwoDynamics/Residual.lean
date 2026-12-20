import RankTwoDynamics.Leaders

/-! The internal mass outside a given set of leaders. Integrating
the one-step density on its complement accounts for arbitrary
diffuse mass in the remainder. -/

noncomputable section

namespace LinearRate.RankTwo

open AnalyticSpectrum.Uncross MeasureTheory

variable {X : Type*} [Lattice X] [OrderTop X] [MeasurableSpace X]
  (μ : ProbabilityMeasure X) (D : Dimension X) (op : Operations X)

theorem restricted_step (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    {U : Set X} (hu : MeasurableSet U) (hs : U ⊆ interiorSet D)
    {b : ℝ} (hb : ∀ x ∈ U, point μ x ≤ b) :
    (1-internal D μ) * (μ : Measure X).real U ≤ (op.uncross μ : Measure X).real U ∧
    (op.uncross μ : Measure X).real U ≤ (1-internal D μ+b) * (μ : Measure X).real U := by
  have hm := D.measurable_crossings op hd
  have hi : Integrable (bit U) (μ : Measure X) := (integrable_const _).indicator hu
  have hg : Integrable (fun z => bit U z * keep μ z) (μ : Measure X) :=
    bounded_integrable ((measurable_const.indicator hu).mul (keep_measurable μ hm))
      (fun _ => mul_nonneg (bit_nonneg _ _) (keep_nonneg μ _))
      (fun _ => mul_le_one₀ (bit_le _ _) (keep_nonneg μ _) (keep_le μ _)) _
  have ho (x : X) (hx : x ∉ interiorSet D) : bit U x = 0 :=
    Set.indicator_of_notMem (show x ∉ U from fun hz => hx (hs hz)) _
  have he := density μ D op hd h (bit U) (measurable_const.indicator hu)
    (bit_nonneg _) (bit_le _) ho
  rw [bit_mass hu] at he
  have hh (x : X) :
      (1-internal D μ) * bit U x ≤ bit U x * keep μ x ∧
      bit U x * keep μ x ≤ (1-internal D μ+b) * bit U x := by
    by_cases hx : x ∈ U
    · rw [bit, Set.indicator_of_mem hx, one_mul, mul_one, mul_one, keep,
        degree_eq D op μ hd h (hs hx)]
      constructor <;> linarith only [point_nonneg μ x, hb x hx]
    rw [bit, Set.indicator_of_notMem hx, zero_mul, mul_zero, mul_zero]
    exact ⟨le_rfl, le_rfl⟩
  have h₁ := integral_mono (hi.const_mul (1-internal D μ)) hg (fun x => (hh x).1)
  have h₂ := integral_mono hg (hi.const_mul (1-internal D μ+b)) (fun x => (hh x).2)
  rw [integral_const_mul, bit_mass hu, ← he] at h₁ h₂
  exact ⟨h₁, h₂⟩

variable {S : Finset X} {a η : ℝ}

include op in
theorem residual_eq (hd : Measurable D.dim) (hl : Leaders μ D S a η) :
    (μ : Measure X).real (interiorSet D \ (S : Set X)) =
      internal D μ - (S.card : ℝ)*a := by
  haveI := D.measurable_singletons (D.measurable_crossings op hd) hd
  rw [measureReal_diff hl.internal S.finite_toSet.measurableSet, leader_mass μ D op hd hl]
  rfl

include op in
theorem leader_diagonal (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    (hl : Leaders μ D S a η) :
    let m := (S.card : ℝ)
    let r := internal D μ
    let y := r-m*a
    0 ≤ r^2 - m*a^2 - prob μ ∧
      r^2 - m*a^2 - prob μ ≤ min ((1-η)*a) y * y := by
  haveI := D.measurable_singletons (D.measurable_crossings op hd) hd
  let U := interiorSet D \ (S : Set X)
  have hb (x : X) (hx : x ∈ U) :
      point μ x ≤ min ((1-η)*a) ((μ : Measure X).real U) :=
    le_min (hl.rest x hx.1 hx.2) (measureReal_mono (Set.singleton_subset_iff.mpr hx))
  have hu := (interior_measurable D hd).diff S.finite_toSet.measurableSet
  have hh := restricted_step μ D op hd h hu Set.diff_subset hb
  rw [residual_eq μ D op hd hl, residual_eq _ D op hd (leader_step μ D op hd h hl),
    internal_step μ D op hd h] at hh
  dsimp only
  constructor <;> linarith only [hh.1, hh.2]

end LinearRate.RankTwo
