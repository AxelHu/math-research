import JointCap.TubePull

noncomputable section

open MeasureTheory Real Filter Topology
open scoped ENNReal

namespace JointCap

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open scoped Classical
variable [MeasurableSpace V] {μ : Measure V} {K : Set (V →L[ℝ] Y)}
  {X : Set V} {P : V →L[ℝ] Y} {η T q v ρ C L : ℝ}

omit [MeasurableSpace V] in
/-- A uniform bound on the oscillation uses only compactness of the
carrier and of the reference family. Additive constants in F are free. -/
theorem bounded_readings (hX : IsCompact X) (hK : IsCompact K)
    (hne : K.Nonempty) (hη : 0 ≤ η) :
    ∃ D ≥ (0 : ℝ), ∀ P ∈ K, ∀ F : V → Y, Near X P F η →
      ∀ x ∈ X, ∀ z ∈ X, dist (F x) (F z) ≤ D := by
  obtain ⟨M, hM⟩ := Metric.isBounded_iff.mp hX.isBounded
  obtain ⟨Q, _, hQ⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
  refine ⟨(η + ‖Q‖) * max 0 M, mul_nonneg (add_nonneg hη (norm_nonneg _))
    (le_max_left _ _), ?_⟩
  intro P hp F hf x hx z hz
  have hD : dist x z ≤ max 0 M := (hM hx hz).trans (le_max_right _ _)
  have hP : ‖P (x - z)‖ ≤ ‖Q‖ * max 0 M :=
    (P.le_opNorm _).trans (mul_le_mul (hQ hp) (by simpa [dist_eq_norm] using hD)
      (norm_nonneg _) (norm_nonneg _))
  rw [dist_eq_norm, add_mul]
  exact (norm_le_norm_sub_add (F x - F z) (P (x - z))).trans
    (add_le_add ((hf.diff _ hx _ hz).trans (mul_le_mul_of_nonneg_left hD hη)) hP)

variable [IsProbabilityMeasure μ] {m : Measure V} [IsProbabilityMeasure m]
  {F : V → Y} {D t : ℝ}

omit [NormedSpace ℝ V] [NormedAddCommGroup V] [NormedSpace ℝ Y] in
theorem terminal_tube (hμ : ∀ᵐ x ∂μ, x ∈ X)
    (hF : ∀ x ∈ X, ∀ z ∈ X, dist (F x) (F z) ≤ D)
    (hD : 0 ≤ D) (hq : q < 1) (hv : 0 ≤ v) (ht : t ≤ T) (y : Y) :
    m.real (Tube X F y (exp (-t))) ≤
      exp (T * ((1 - q) * v)) *
        (μ.real (Tube X F y ((1 + D * exp T) * exp (-t)))) ^ q *
        (exp (-t)) ^ ((1 - q) * v) := by
  rcases (Tube X F y (exp (-t))).eq_empty_or_nonempty with he | ⟨z, hz⟩
  · rw [he, measureReal_empty]
    exact mul_nonneg (mul_nonneg (exp_pos _).le (Real.rpow_nonneg measureReal_nonneg _))
      (Real.rpow_nonneg (exp_pos _).le _)
  have hr : D + exp (-t) ≤ (1 + D * exp T) * exp (-t) := by
    rw [add_mul, one_mul, mul_assoc, ← exp_add, add_comm (exp (-t))]
    exact add_le_add_left (le_mul_of_one_le_right hD
      (Real.one_le_exp_iff.mpr (by linarith))) _
  have hall : μ.real (Tube X F y ((1 + D * exp T) * exp (-t))) = 1 := by
    refine Eq.trans (measureReal_congr (t := Set.univ) ?_) probReal_univ
    filter_upwards [hμ] with x hx
    apply propext
    refine iff_of_true ⟨hx, Metric.mem_closedBall.mpr ?_⟩ (Set.mem_univ x)
    exact (dist_triangle _ (F z) _).trans ((add_le_add (hF x hx z hz.1)
      (Metric.mem_closedBall.mp hz.2)).trans hr)
  rw [hall, Real.one_rpow, mul_one, ← Real.exp_mul, ← exp_add, ← add_mul]
  exact measureReal_le_one.trans (Real.one_le_exp_iff.mpr (mul_nonneg
    (by linarith) (mul_nonneg (sub_nonneg.mpr hq.le) hv)))

end JointCap
