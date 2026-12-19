import JointCap.TubePower

noncomputable section

open MeasureTheory Real Filter Topology
open scoped ENNReal

namespace JointCap

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open scoped Classical
variable [MeasurableSpace V] {μ : Measure V} {K : Set (V →L[ℝ] Y)}
  {X : Set V} {P : V →L[ℝ] Y} {η T q v ρ C L : ℝ}

variable {F : V → Y} {a : Family V} {m : Measure V}

theorem scaled_preimage (hx : a.Preserves X) (hm : ∀ᵐ x ∂m, x ∈ X)
    (i : a.I) (F : V → Y) (y : Y) (L t : ℝ) :
    m.real (a.atPoint i ⁻¹' Tube X F y (L * exp (-t))) =
      m.real (Tube X (Pull a i F) (exp (a.duration i) • y)
        (L * exp (-(t - a.duration i)))) := by
  apply measureReal_congr
  filter_upwards [hm] with x h
  change (a.atPoint i x ∈ Tube X F y (L * exp (-t))) =
      (x ∈ Tube X (Pull a i F) (exp (a.duration i) • y)
        (L * exp (-(t - a.duration i))))
  simp only [Tube, Set.mem_inter_iff, Set.mem_preimage, hx i h, h, true_and,
    Metric.mem_closedBall, Pull, dist_smul₀, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  rw [show L * exp (-(t - a.duration i)) = exp (a.duration i) * (L * exp (-t)) by
    rw [neg_sub, sub_eq_add_neg, exp_add]; ring]
  exact propext (mul_le_mul_iff_right₀ (exp_pos _)).symm

omit [NormedSpace ℝ Y] in
theorem miss_zero (hm : ∀ᵐ x ∂m, x ∈ X) (i : a.I)
    {y : Y} {r : ℝ} (h : ¬ Hit a X F y r i) :
    m.real (a.atPoint i ⁻¹' Tube X F y r) = 0 := by
  have he : m (a.atPoint i ⁻¹' Tube X F y r) = 0 := by
    have hz : m (Xᶜ) = 0 := hm
    exact measure_mono_null (fun x ht hx => h ⟨x, hx, ht⟩) hz
  simp [Measure.real, he]

/-- An equal-time estimate against an enlarged tube of the original law.
The single comparison measure is uniform in the readout, center and time. -/
def TubeUntil (μ m : Measure V) (X : Set V) (P : V →L[ℝ] Y) (η q v C L u : ℝ) : Prop :=
  ∀ (F : V → Y), Near X P F η → ∀ (y : Y) (t : ℝ), t ≤ u →
    m.real (Tube X F y (exp (-t))) ≤
      C * (μ.real (Tube X F y (L * exp (-t)))) ^ q * (exp (-t)) ^ ((1 - q) * v)

theorem TubeUntil.preimage {u t : ℝ} (i : a.I)
    (h : TubeUntil μ m X (P.comp (a.U i)) η q v C L u)
    (hμ : ∀ᵐ x ∂μ, x ∈ X) (hm : ∀ᵐ x ∂m, x ∈ X)
    (hx : a.Preserves X) (hu : ‖a.U i‖ ≤ 1) (hη : 0 ≤ η)
    (hf : Near X P F η) (y : Y) (ht : t - a.duration i ≤ u) :
    m.real (a.atPoint i ⁻¹' Tube X F y (exp (-t))) ≤
      C * (μ.real (a.atPoint i ⁻¹' Tube X F y (L * exp (-t)))) ^ q *
        exp (-(t - a.duration i)) ^ ((1 - q) * v) := by
  have he := scaled_preimage hx hm i F y 1 t
  simp only [one_mul] at he
  rw [he, scaled_preimage hx hμ]
  exact h _ (hf.pull hη hx i hu) _ _ ht

end JointCap
