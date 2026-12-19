import JointCap.Test
import JointCap.Potential

noncomputable section

open MeasureTheory Real Filter Topology
open scoped ENNReal

namespace JointCap

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open scoped Classical

variable [MeasurableSpace V] {μ : Measure V} {K : Set (V →L[ℝ] Y)}
  {X : Set V} {η T q v ρ : ℝ}

variable [BorelSpace V]

/-- Recover the measure equation from its real-valued version on events. -/
theorem Family.Valid.eq_measure [IsProbabilityMeasure μ] {a : Family V}
    (ha : a.Valid μ K) :
    μ = ∑ i, ENNReal.ofReal (a.p i) • μ.map (a.atPoint i) := by
  ext s hs
  have eq := congrArg ENNReal.ofReal (ha.law s hs)
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg
    (ha.nonneg i) measureReal_nonneg)] at eq
  simpa only [Measure.finset_sum_apply, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply (a.measurable_atPoint _) hs, measureReal_def,
    ENNReal.ofReal_mul (ha.nonneg _), ENNReal.ofReal_toReal (measure_ne_top _ _)] using eq

theorem average_equation {a : Family V} (c : a.I → ℝ) (hc : ∀ i, 0 ≤ c i)
    (N : a.I → Measure V) (hN : ∀ i, IsFiniteMeasure (N i)) (f : Test V) :
    f.avg (∑ i, ENNReal.ofReal (c i) • (N i).map (a.atPoint i)) =
      ∑ i, c i * (f.pull (a.measurable_atPoint i)).avg (N i) := by
  unfold Test.avg
  rw [integral_finset_sum_measure]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_smul_measure, ENNReal.toReal_ofReal (hc i), smul_eq_mul,
      integral_map_of_stronglyMeasurable (a.measurable_atPoint i) f.measurable.stronglyMeasurable]
    rfl
  · intro i _
    letI := hN i
    exact (f.integrable ((N i).map (a.atPoint i))).smul_measure ENNReal.ofReal_ne_top

theorem Family.Valid.avg [IsProbabilityMeasure μ] {a : Family V}
    (ha : a.Valid μ K) (f : Test V) :
    f.avg μ = ∑ i, a.p i * (f.pull (a.measurable_atPoint i)).avg μ := by
  exact (congrArg f.avg ha.eq_measure).trans
    (average_equation (a := a) a.p ha.nonneg (fun _ => μ) (fun _ => inferInstance) f)

theorem Scheme.transfer_avg (D : Scheme μ K X η T q v ρ)
    (P : K) (N : K → Measure V) (hN : ∀ Q, IsFiniteMeasure (N Q)) (f : Test V) :
    f.avg (D.transfer N P) = ∑ i, (D.block P).factor i *
      (f.pull ((D.block P).family.measurable_atPoint i)).avg (N (D.child P i)) :=
  average_equation (a := (D.block P).family) _ (fun i => ((D.block P).factor_pos i).le)
    (fun i => N (D.child P i)) (fun i => hN (D.child P i)) f

end JointCap
