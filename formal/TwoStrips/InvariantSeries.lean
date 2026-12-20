import TwoStrips.CriticalLaw
import TwoStrips.SeriesMoment
import TwoStrips.ProductInvariance
import TwoStrips.AtomFreeSeries

/-!
# An invariant nonatomic law of arbitrarily small first moment

The factors are chosen directly from the vanishing energy infimum.
All random variables live on the countable product of the circle.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
namespace TwoStrips.Critical
open CircleAtoms ProductInvariance SeriesMoment

private def lifted (i : ℕ) (x : Ω) := realLift (x i)

private lemma lift_measurable (i : ℕ) : Measurable (lifted i) :=
  measurable_realLift.comp (measurable_pi_apply i)

private lemma lift_integrable (π : Measure Ω) [IsProbabilityMeasure π] (i : ℕ) :
    Integrable (lifted i) π := by
  refine Integrable.of_bound (lift_measurable i).aestronglyMeasurable (1/2) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,lifted,abs_realLift]
  simpa only [abs_one] using AddCircle.norm_le_half_period (1:ℝ) (x := x i) one_ne_zero

private lemma lift_moment (ν : ℕ → Measure C) [∀ i, IsProbabilityMeasure (ν i)] (i : ℕ) :
    (∫ x, |lifted i x| ∂Measure.infinitePi ν) = firstMoment (ν i) := by
  unfold firstMoment lifted
  simp_rw [abs_realLift]
  rw [← coordinate_law ν i]
  exact (integral_map (measurable_pi_apply i).aemeasurable
    continuous_norm.aestronglyMeasurable).symm

private lemma lift_cap (P : ℕ) (hP : 2 ≤ P) (ν : ℕ → Measure C)
    [∀ i, IsProbabilityMeasure (ν i)] (ok : ∀ i, admissible P (ν i)) (i : ℕ) (a : ℝ) :
    Measure.infinitePi ν {x | lifted i x = a} ≤ 1/2 := by
  have cap := singleton_le_half P hP (ν i) (ok i).1.1 (ok i).1.2 (ok i).2 (a : C)
  rw [← coordinate_law ν i,Measure.map_apply (measurable_pi_apply i)
    (measurableSet_singleton _)] at cap
  refine (measure_mono ?_).trans cap
  intro x hx
  change x i = (a : C)
  rw [← show realLift (x i) = a from hx,coe_realLift]

private def sumPoint (x : Ω) : C := (↑(∑' i, lifted i x) : C)

private lemma circle_limit (x : Ω) (hx : Summable (fun i => lifted i x)) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, x i) atTop (𝓝 (sumPoint x)) := by
  let f := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1:ℝ))
  have add (n : ℕ) : f (∑ i ∈ Finset.range n, lifted i x) = ∑ i ∈ Finset.range n, x i := by
    rw [map_sum]
    exact Finset.sum_congr rfl (fun i _ => coe_realLift (x i))
  have lim := ((AddCircle.continuous_mk' (1:ℝ)).tendsto _).comp hx.hasSum.tendsto_sum_nat
  exact lim.congr' (Eventually.of_forall add)

/-- From any summable family satisfying the two invariances and the grid exclusion. -/
theorem build_from_factors (P : ℕ) (hP : 2 ≤ P) (ν : ℕ → Measure C)
    [∀ i, IsProbabilityMeasure (ν i)] (ok : ∀ i, admissible P (ν i))
    (hs : Summable (fun i => firstMoment (ν i))) :
    ∃ σ : ProbabilityMeasure C, invariant P σ ∧ NoAtoms (σ : Measure C) ∧
      firstMoment σ ≤ ∑' i, firstMoment (ν i) := by
  let π := Measure.infinitePi ν
  have hI := lift_integrable π
  have hS : Summable (fun i => ∫ x, |lifted i x| ∂π) := by
    simpa only [π,lift_moment] using (show Summable (fun i => firstMoment (ν i)) from hs)
  have joint : iIndepFun lifted π :=
    (coordinates_independent ν).comp (fun _ => realLift) (fun _ => measurable_realLift)
  have realSum := ae_summable hI hS
  have ha : AEMeasurable sumPoint π := aemeasurable_circle_tsum hI hS
  have limits := realSum.mono circle_limit
  refine ⟨⟨π.map sumPoint,circleLaw_isProbability hI hS⟩,
    ⟨sum_law_invariant ν P (fun i => (ok i).1.1) ha limits,
     sum_law_invariant ν (2*P+1) (fun i => (ok i).1.2) ha limits⟩,
    (AtomFreeSeries.tsum_noAtoms π lifted lift_measurable joint realSum
      (lift_cap P hP ν ok)).2,?_⟩
  refine (circle_firstMoment_le hI hS).trans_eq ?_
  exact tsum_congr (lift_moment ν)

theorem arbitrarily_small (P : ℕ) (hP : 2 ≤ P) (zero : sInf (energies P) = 0)
    {ε : ℝ} (he : 0 < ε) :
    ∃ σ : ProbabilityMeasure C, invariant P σ ∧ NoAtoms (σ : Measure C) ∧
      firstMoment σ ≤ ε := by
  obtain ⟨ν,ok,hs,cost⟩ := choose_factors P hP zero he
  obtain ⟨σ,inv,nn,cheap⟩ := build_from_factors P hP (fun i => (ν i : Measure C)) ok hs
  exact ⟨σ,inv,nn,cheap.trans cost⟩

end TwoStrips.Critical
