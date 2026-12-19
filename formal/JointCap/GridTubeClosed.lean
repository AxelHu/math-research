import JointCap.GridTubeLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IsLUB

/-! Returning to closed tubes at the same radius with the same
constants. In particular the observation may charge a tube boundary. -/

noncomputable section

open MeasureTheory Filter Topology

namespace JointCap

variable {V Y : Type*} [MetricSpace V] [NormedAddCommGroup Y]
  [MeasurableSpace V] [BorelSpace V] {X : Set V} {F : V → Y}
  {μ ν : Measure V} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {C L q v r : ℝ}

theorem closed_tube_mass_tendsto (hX : IsCompact X) (hF : ContinuousOn F X)
    (y : Y) (hL : 0 ≤ L) {s : ℕ → ℝ} (hs : Antitone s)
    (hr : ∀ n, r ≤ s n) (ht : Tendsto s atTop (𝓝 r)) :
    Tendsto (fun n => μ.real (Tube X F y (L * s n))) atTop
      (𝓝 (μ.real (Tube X F y (L * r)))) := by
  let A := fun n => Tube X F y (L * s n)
  have hm : ∀ n, NullMeasurableSet (A n) μ := fun _ =>
    (hF.preimage_isClosed_of_isClosed hX.isClosed
      Metric.isClosed_closedBall).measurableSet.nullMeasurableSet
  have hmono : Antitone A := fun _ _ hij _ hx =>
    ⟨hx.1, Metric.closedBall_subset_closedBall (mul_le_mul_of_nonneg_left (hs hij) hL) hx.2⟩
  have he : (⋂ n, A n) = Tube X F y (L * r) := by
    ext x
    rw [Set.mem_iInter]
    constructor
    · intro hx
      have hcont : Tendsto (fun n => L * s n) atTop (𝓝 (L * r)) :=
        tendsto_const_nhds.mul ht
      refine ⟨(hx 0).1, Metric.mem_closedBall.mpr (ge_of_tendsto hcont ?_)⟩
      exact Eventually.of_forall fun n => Metric.mem_closedBall.mp (hx n).2
    · exact fun hx n => ⟨hx.1,
        Metric.closedBall_subset_closedBall (mul_le_mul_of_nonneg_left (hr n) hL) hx.2⟩
  have he' := tendsto_measure_iInter_atTop hm hmono ⟨0, measure_ne_top μ _⟩
  rw [he] at he'
  exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp he'

/-- No continuity of the tube boundary mass in the radius is assumed.
The closed reference tubes converge from above, including at zero mass
with exponent zero, where real exponentiation is identically one. -/
theorem closed_tube_of_open (hX : IsCompact X) (hF : ContinuousOn F X)
    (y : Y) (hL : 0 ≤ L) (hq : 0 ≤ q) (hr : 0 < r)
    (ho : ∀ s > r, ν.real (OpenTube X F y s) ≤
      C * (μ.real (Tube X F y (L * s))) ^ q * s ^ ((1 - q) * v)) :
    ν.real (Tube X F y r) ≤
      C * (μ.real (Tube X F y (L * r))) ^ q * r ^ ((1 - q) * v) := by
  obtain ⟨s, ha, hs, ht⟩ := exists_seq_strictAnti_tendsto r
  have hm := closed_tube_mass_tendsto (μ := μ) hX hF y hL ha.antitone
    (fun n => (hs n).le) ht
  have ht' := ((tendsto_const_nhds (x := C)).mul
    (hm.rpow_const (Or.inr hq))).mul (ht.rpow_const (p := (1 - q) * v) (Or.inl hr.ne'))
  apply ge_of_tendsto ht'
  refine Eventually.of_forall fun n => ?_
  have hsub : Tube X F y r ⊆ OpenTube X F y (s n) :=
    fun _ hx => ⟨hx.1, Metric.closedBall_subset_ball (hs n) hx.2⟩
  exact (measureReal_mono (μ := ν) hsub).trans (ho _ (hs n))

/-- The same probability can be used for all the observations and
centre/radius pairs. Each estimate need only hold eventually for that
particular tube. The constants need no enlargement at the limit. -/
theorem tube_limit_closed (hX : IsCompact X) (m : ℕ → Measure V)
    (hp : ∀ n, IsProbabilityMeasure (m n)) (hs : ∀ n, ∀ᵐ x ∂m n, x ∈ X)
    (C L q v : ℝ) (hL : 0 < L) (hq : 0 ≤ q) :
    ∃ ν : Measure V, IsProbabilityMeasure ν ∧ (∀ᵐ x ∂ν, x ∈ X) ∧
      ∀ F : V → Y, ContinuousOn F X → ∀ y : Y,
        (∀ r > 0, ∀ᶠ n in atTop, (m n).real (Tube X F y r) ≤
          C * (μ.real (Tube X F y (L * r))) ^ q * r ^ ((1 - q) * v)) →
        ∀ r > 0, ν.real (Tube X F y r) ≤
          C * (μ.real (Tube X F y (L * r))) ^ q * r ^ ((1 - q) * v) := by
  obtain ⟨ν, hν, hνX, hu⟩ := tube_limit (Y := Y) hX m hp hs
  refine ⟨ν, hν, hνX, ?_⟩
  intro F hF y hb r hr
  haveI : IsProbabilityMeasure ν := hν
  apply closed_tube_of_open hX hF y hL.le hq hr
  intro s hs'
  exact hu F hF y s _ (hb s (hr.trans hs'))

end JointCap
