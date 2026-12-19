import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import ConditionalPowers.DyadicEnergy
import ConditionalPowers.PowerExpansion
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal
namespace ConditionalPowers.OrthogonalChartBalls
variable {X Y Z F:Type*} [MeasurableSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [MeasurableSpace Z] [BorelSpace Z] [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option backward.isDefEq.respectTransparency false in
omit [MeasurableSpace Y] [BorelSpace Y] [MeasurableSpace Z] [BorelSpace Z] in
/-- Project an arbitrary target center to the range of the chart.
The transformed test is bounded by a ball of the *same* radius in
the original projection. No surjectivity or scale-dependent loss. -/
theorem center (R:F→L[ℝ]Y) (T:F→L[ℝ]Z) (h:∀ x,‖T x‖=‖R x‖) (z:Z) :
    ∃ y:Y,∀ w:F,dist (R w) y≤dist (T w) z := by
  let S:=T.toLinearMap.range
  letI : CompleteSpace T.toLinearMap.range:=FiniteDimensional.complete ℝ _
  let z₀:S:=S.orthogonalProjection z
  obtain ⟨w₀,hw₀⟩:=z₀.property
  have eq : T w₀=(z₀:Z):=hw₀
  refine ⟨R w₀,?_⟩
  intro w
  have hw : T w∈S:=⟨w,rfl⟩
  let u:S:=⟨T w,hw⟩
  have e₁:S.orthogonalProjection (T w)=u:=S.orthogonalProjection_mem_subspace_eq_self u
  have he : ‖T w-(z₀:Z)‖=‖S.orthogonalProjection (T w-z)‖ := by rw [map_sub,e₁];rfl
  rw [dist_eq_norm,dist_eq_norm,←map_sub,←h,map_sub,eq,he]
  exact S.norm_orthogonalProjection_apply_le _

/-- Applies both to the literal parameter tube and to an atomic law
of sums of prefixes, by taking f to be the corresponding source sum. -/
theorem same_radius (μ:Measure X) (f:X→F) (R:F→L[ℝ]Y) (T:F→L[ℝ]Z)
    (hR:Measurable (R ∘ f)) (hT:Measurable (T ∘ f)) (h:∀ x,‖T x‖=‖R x‖)
    (r:ℝ) (A:ℝ≥0∞) (hcap:∀ y:Y,μ.map (R ∘ f) (closedBall y r)≤A) (z:Z) :
    μ.map (T ∘ f) (closedBall z r)≤A := by
  obtain ⟨y,hy⟩:=center R T h z
  have hsub : (T ∘ f) ⁻¹' closedBall z r⊆(R ∘ f) ⁻¹' closedBall y r :=
    fun x hx=>(hy (f x)).trans hx
  have hh:=hcap y
  rw [Measure.map_apply hR isClosed_closedBall.measurableSet] at hh
  rw [Measure.map_apply hT isClosed_closedBall.measurableSet]
  exact (measure_mono hsub).trans hh
theorem atomic_power {I:Type*} [Fintype I] (n:ℕ) (p:(Fin n→I)→ℝ≥0∞) (x:I→F)
    (R:F→L[ℝ]Y) (T:F→L[ℝ]Z) (h:∀ a,‖T a‖=‖R a‖) (r:ℝ) (A:ℝ≥0∞)
    (hcap:∀ y:Y,DyadicEnergy.atomic p (PowerExpansion.powerPosition (fun i=>R (x i))) (closedBall y r)≤A) (z:Z) :
    DyadicEnergy.atomic p (PowerExpansion.powerPosition (fun i=>T (x i))) (closedBall z r)≤A := by
  classical
  obtain ⟨y,hy⟩:=center R T h z
  apply le_trans _ (hcap y)
  simp only [DyadicEnergy.atomic,Measure.finset_sum_apply,Measure.smul_apply,smul_eq_mul,Measure.dirac_apply' _ isClosed_closedBall.measurableSet]
  apply Finset.sum_le_sum
  intro v _
  apply mul_le_mul_right
  have hsub : PowerExpansion.powerPosition (fun i=>T (x i)) v∈closedBall z r →
      PowerExpansion.powerPosition (fun i=>R (x i)) v∈closedBall y r := by
    intro h₁
    have e:=hy (PowerExpansion.powerPosition x v)
    simp only [PowerExpansion.powerPosition,map_sum] at e
    exact e.trans h₁
  by_cases ht:PowerExpansion.powerPosition (fun i=>T (x i)) v∈closedBall z r
  · simp [Set.indicator_of_mem ht,Set.indicator_of_mem (hsub ht)]
  · simp [Set.indicator_of_notMem ht]
#print axioms atomic_power
#print axioms same_radius
end ConditionalPowers.OrthogonalChartBalls
