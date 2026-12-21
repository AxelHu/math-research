import CutOverlaps.DynamicApproximation

/-! Mass of a genuine projected ball centred at the coding point.
The radius here is the fixed diameter needed by the single-block
compatibility test. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical RealInnerProductSpace Function
namespace CutOverlaps.Dictionary.Past.Quotient
open Transfer Packet Components Phase Dynamic

variable {Ω E : Type*} [MeasurableSpace Ω] [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → E)

def localMass (h : ℝ) (x : Ω) := μ.real {y | dist (X y) (X x) < h}

theorem local_meas (mx : Measurable X) (h : ℝ) : Measurable (localMass μ X h) := by
  let S := {z : Ω × Ω | dist (X z.2) (X z.1) < h}
  have m : MeasurableSet S :=
    measurableSet_lt ((mx.comp measurable_snd).dist (mx.comp measurable_fst)) measurable_const
  exact (measurable_measure_prodMk_left (ν := μ) m).ennreal_toReal

omit [IsProbabilityMeasure μ] [SecondCountableTopology E] in
theorem local_map (mx : Measurable X) (h : ℝ) (x : Ω) :
    localMass μ X h x = (μ.map X).real (Metric.ball (X x) h) := by
  rw [measureReal_def,Measure.map_apply mx Metric.isOpen_ball.measurableSet]
  rfl

variable {A K : Type*} [Fintype K] [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (p : Process A)
    {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)

def heavy (u : Axis K) (k : ℕ) (t : ℝ) :=
  {x | tolerance (t*k) < localMass p.law (sight r norm u.val) (diameter K * period k) x}

theorem measurable_heavy (u : Axis K) (k : ℕ) (t : ℝ) :
    MeasurableSet (heavy p r norm u k t) :=
  measurableSet_lt measurable_const (local_meas _ _ (visible _ _ _) _)

def lower (R : ℝ) := ∀ t : ℝ, t < R → ∀ ε : ℝ, 0 < ε →
  ∀ᶠ k : ℕ in atTop, ∀ u : Axis K, p.law.real (heavy p r norm u k t) ≤ ε

def higher (R : ℝ) :=
  ∃ t q : ℝ, R < t ∧ 0 < q ∧
  ∀ᶠ k : ℕ in atTop, ∀ u : Axis K, q ≤ p.law.real (heavy p r norm u k t)ᶜ

omit [Fintype A] [Nonempty A] [MeasurableSingletonClass A] in
theorem heavy_mono (u : Axis K) (k : ℕ) {t v : ℝ} (le : t ≤ v) :
    heavy p r norm u k t ⊆ heavy p r norm u k v := by
  intro x hx
  exact lt_of_le_of_lt (tolerance_anti (mul_le_mul_of_nonneg_right le (Nat.cast_nonneg _))) hx

end CutOverlaps.Dictionary.Past.Quotient
