import CutOverlaps.QuotientResult

/-! Closed balls for the image measure itself. A fixed multiple
of the radius costs a fixed number of levels and an arbitrarily
small loss in the exponent, with no boundary-null assumption. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical RealInnerProductSpace Function
namespace CutOverlaps.Dictionary.Past.Quotient
open Transfer Packet Components Phase Dynamic

variable {K : Type*} [Fintype K] (μ : Measure (Space K))
    [IsProbabilityMeasure μ] (Q : Space K → Space K)

def massAt (k : ℕ) (H : ℝ) (x : Space K) :=
  μ.real {y | dist (Q y) (Q x) ≤ H*period k}

def centres (k : ℕ) (H t : ℝ) :=
  {x | tolerance (t*k) < massAt μ Q k H x}

theorem measurable_mass (mq : Measurable Q) (k : ℕ) (H : ℝ) :
    Measurable (massAt μ Q k H) := by
  let S := {z : Space K × Space K | dist (Q z.2) (Q z.1) ≤ H*period k}
  have m : MeasurableSet S :=
    measurableSet_le ((mq.comp measurable_snd).dist (mq.comp measurable_fst)) measurable_const
  exact (measurable_measure_prodMk_left (ν := μ) m).ennreal_toReal

theorem measurable_centres (mq : Measurable Q) (k : ℕ) (H t : ℝ) :
    MeasurableSet (centres μ Q k H t) :=
  measurableSet_lt measurable_const (measurable_mass μ Q mq _ _)

theorem meas_axis (u : Axis K) : Measurable (project u.val) :=
  (show Continuous (project u.val) by unfold project; fun_prop).measurable

theorem after_offset {P : ℕ → Prop} (j : ℕ) (h : ∀ᶠ k in atTop, P (k+j)) :
    ∀ᶠ k in atTop, P k := by
  obtain ⟨N,g⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (N+j)] with k hk
  rw [←Nat.sub_add_cancel (show j ≤ k by omega)]
  exact g _ (by omega)

theorem offset (K : Type*) [Fintype K] {b t : ℝ} (bt : b < t) (H : ℝ) :
    ∃ j : ℕ, ∀ᶠ k : ℕ in atTop,
      H*period (k+j) < diameter K*period k ∧ b*(↑(k+j:ℕ):ℝ) ≤ t*k := by
  have pd : 0 < diameter K := by
    unfold diameter
    have := extent_nn K
    positivity
  obtain ⟨j,big⟩ := pow_unbounded_of_one_lt (H / diameter K) (by norm_num : (1:ℝ) < 2)
  refine ⟨j,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (b*j / (t-b)))] with k hk
  constructor
  · refine (mul_lt_mul_of_pos_right ((div_lt_iff₀ pd).mp big)
      (period_pos (k+j))).trans_eq ?_
    rw [Angles.period_add]
    change (2:ℝ)^j * diameter K * (period k * period j) = _
    calc
      _ = diameter K * period k * ((2:ℝ)^j * period j) := by ring
      _ = _ := by rw [TestGeometry.cancel_period,mul_one]
  rw [Nat.cast_add]
  have h := (div_le_iff₀ (sub_pos.mpr bt)).mp hk
  linarith only [h]

variable {A : Type*} [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (p : Process A)
    {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)

theorem mass_lt_open (mq : Measurable Q) {k : ℕ} {H R : ℝ} (wide : H*period k < R)
    (x : Path A) : massAt (Natural.image r norm p) Q k H (Natural.code r norm x) ≤
    localMass p.law (Q ∘ Natural.code r norm) R x := by
  unfold massAt Natural.image
  rw [measureReal_def,Measure.map_apply (Natural.measurable r norm)
    (measurableSet_le (mq.dist measurable_const) measurable_const)]
  exact measureReal_mono fun _ h => lt_of_le_of_lt h wide

theorem shifted {b t : ℝ} (bt : b < t) (H : ℝ) :
    ∃ j : ℕ, ∀ᶠ k : ℕ in atTop, ∀ u : Axis K,
      Natural.code r norm ⁻¹' centres (Natural.image r norm p) (project u.val) (k+j) H b ⊆
        heavy p r norm u k t := by
  obtain ⟨j,run⟩ := offset K bt H
  refine ⟨j,?_⟩
  filter_upwards [run] with k hk u x hx
  exact lt_of_le_of_lt (tolerance_anti hk.2)
    (lt_of_lt_of_le hx (mass_lt_open _ p r norm (meas_axis u) hk.1 x))

end CutOverlaps.Dictionary.Past.Quotient
