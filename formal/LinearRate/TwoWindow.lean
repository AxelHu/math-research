import LinearRate.TwoEnvelope
import ChainDynamics.Variation

/-! Exact finite-window variation and simultaneous attainment of
all three envelopes on every rank-two lattice with a crossing. -/

noncomputable section

namespace LinearRate.RankTwo

open AnalyticSpectrum.Uncross MeasureTheory
open scoped ENNReal

variable {X : Type*} [Lattice X] [OrderTop X] [MeasurableSpace X]
  (μ : ProbabilityMeasure X) (D : Dimension X) (op : Operations X)

theorem tv_between (hd : Measurable D.dim) (h : D.dim ⊤ = 2) (n k : ℕ) :
    tv (op.iterate μ n) (op.iterate μ (n+k)) =
      op.remaining μ n - op.remaining μ (n+k) := by
  rw [Nat.add_comm n k]
  exact (distance_between op μ D hd h n k).csSup_eq

theorem tv_limit (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    {ν : ProbabilityMeasure X} {s : Finset X} (hν : ChainLimit op μ ν s) (n : ℕ) :
    tv (op.iterate μ n) ν = op.remaining μ n :=
  (distance_limit op μ D hd h hν n).csSup_eq

theorem window_envelope (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    tv (op.iterate μ n) (op.iterate μ (n+k)) ≤ 2 * (halfOrbit n - halfOrbit (n+k)) ∧
    (tv (op.iterate μ n) (op.iterate μ (n+k)) = 2 * (halfOrbit n - halfOrbit (n+k)) ↔
      fullPair μ) := by
  rw [tv_between μ D op hd h]
  have ht := op.remaining_step μ (D.summable_crossing op μ hd)
  induction k, hk using Nat.le_induction with
  | base =>
    have hb := crossing_envelope μ D op hd h hn
    rw [show op.remaining μ n - op.remaining μ (n+1) =
      op.crossingProbability μ n by linarith only [ht n],
      show 2 * (halfOrbit n - halfOrbit (n+1)) =
        2 * halfOrbit n ^ 2 by
          rw [halfOrbit]
          ring]
    exact hb
  | succ k _ ih =>
    have hb := crossing_envelope μ D op hd h (show 1 ≤ n+k by omega)
    rw [← Nat.add_assoc, halfOrbit]
    refine ⟨by linarith only [ht (n+k),ih.1,hb.1],?_,?_⟩
    · intro he
      apply ih.2.mp
      linarith only [ht (n+k),ih.1,hb.1,he]
    intro hp
    linarith only [ht (n+k),ih.2.mpr hp,hb.2.mpr hp]

include op in
omit [OrderTop X] in
theorem full_pair_exists (hd : Measurable D.dim) (hc : (crossings X).Nonempty) :
    ∃ ν : ProbabilityMeasure X, fullPair ν := by
  haveI := D.measurable_singletons (D.measurable_crossings op hd) hd
  obtain ⟨⟨x,y⟩,hxy⟩ := hc
  have hne : x ≠ y := fun he => hxy (Or.inl he.le)
  let ν : ProbabilityMeasure X := ⟨(1 / 2 : ℝ≥0∞) • (Measure.dirac x + Measure.dirac y), by
    constructor
    rw [Measure.smul_apply, Measure.add_apply, measure_univ, measure_univ, smul_eq_mul,
      mul_add, mul_one, ENNReal.add_halves]⟩
  have hm {z : X} (hz : z = x ∨ z = y) : point ν z = 1/2 := by
    change ((1 / 2 : ℝ≥0∞) • (Measure.dirac x + Measure.dirac y) : Measure X).real {z} = _
    rw [measureReal_def, Measure.smul_apply, Measure.add_apply,
      Measure.dirac_apply' _ (measurableSet_singleton z),
      Measure.dirac_apply' _ (measurableSet_singleton z), smul_eq_mul]
    rcases hz with rfl | rfl <;> simp [hne,hne.symm]
  exact ⟨ν,x,y,hxy,hm (Or.inl rfl),hm (Or.inr rfl)⟩

theorem simultaneous_envelopes (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    (hc : (crossings X).Nonempty) :
    ∃ ν : ProbabilityMeasure X, ∀ n : ℕ, 1 ≤ n →
      op.crossingProbability ν n = 2 * halfOrbit n ^ 2 ∧
      op.remaining ν n = 2 * halfOrbit n ∧
      ∀ k : ℕ, 1 ≤ k → tv (op.iterate ν n) (op.iterate ν (n+k)) =
        2 * (halfOrbit n - halfOrbit (n+k)) := by
  obtain ⟨ν,hν⟩ := full_pair_exists D op hd hc
  refine ⟨ν, fun n hn => ⟨(crossing_envelope ν D op hd h hn).2.mpr hν,
    (tail_envelope ν D op hd h hn).2.mpr hν, ?_⟩⟩
  exact fun k hk => (window_envelope ν D op hd h hn hk).2.mpr hν

end LinearRate.RankTwo
