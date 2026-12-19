import ConditionalPowers.OrthogonalChartBalls
import ConditionalPowers.PhysicalJointRows
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Metric
open scoped Classical ENNReal
namespace ConditionalPowers.RawTransverseChart
open PhysicalJointRows
variable {F:Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
local instance kernelComplete {k:ℕ} (P:F→L[ℝ]E k) : CompleteSpace P.ker := by
  letI : CompleteSpace F:=FiniteDimensional.complete ℝ F
  exact P.isClosed_ker.isComplete.completeSpace_coe

set_option backward.isDefEq.respectTransparency false in
/-- No empty chart quantifier: construct a genuine transverse coordinate
map at every center with the given kernel dimension. -/
theorem exists_chart {k l:ℕ} (P:F→L[ℝ]E k) (h:Module.finrank ℝ P.ker=l):
    ∃ T:F→L[ℝ]E l,‖T‖≤1 ∧ (∀ x,‖T x‖=‖P.ker.orthogonalProjection x‖) ∧ Function.Surjective T := by
  let B:OrthonormalBasis (Fin l) ℝ P.ker:=(stdOrthonormalBasis ℝ P.ker).reindex (finCongr h)
  let L:P.ker≃ₗᵢ[ℝ] E l:=B.repr
  let T: F→L[ℝ]E l:=L.toContinuousLinearEquiv.toContinuousLinearMap.comp P.ker.orthogonalProjection
  refine ⟨T,T.opNorm_le_bound zero_le_one (fun x=>?_),(fun x=>L.norm_map _),?_⟩
  · change ‖L (P.ker.orthogonalProjection x)‖≤1*‖x‖;rw [one_mul,L.norm_map];exact P.ker.norm_orthogonalProjection_apply_le _
  · intro y
    refine ⟨(L.symm y:F),?_⟩;change L (P.ker.orthogonalProjection (L.symm y).val)=y
    rw [P.ker.orthogonalProjection_mem_subspace_eq_self,L.apply_symm_apply]

/-- The all-center cap in arbitrary orthonormal transverse coordinates
implies the cap in the ambient orthogonal projection at the same
radius and with exactly the same constant. -/
theorem tube [MeasurableSpace F] [BorelSpace F] {k l:ℕ}
    [MeasurableSpace (F→L[ℝ]E k)] [BorelSpace (F→L[ℝ]E k)] (σ:Measure (F→L[ℝ]E k)) (P:F→L[ℝ]E k)
    (T:F→L[ℝ]E l) (hT:∀ x,‖T x‖=‖P.ker.orthogonalProjection x‖) (θ:E k) (r:ℝ) (A:ℝ≥0∞)
    (h:∀ y,σ.map (fun U=>T (U.adjoint θ)) (closedBall y r)≤A) (y:F) :
    σ.map (fun U=>(P.ker.subtypeL.comp P.ker.orthogonalProjection) (U.adjoint θ)) (closedBall y r)≤A := by
  let f:=fun U:F→L[ℝ]E k=>U.adjoint θ
  have hf:Measurable f:=(((ContinuousLinearMap.adjoint (𝕜:=ℝ) (E:=F) (F:=E k)).continuous).clm_apply continuous_const).measurable
  let Q:=P.ker.subtypeL.comp P.ker.orthogonalProjection
  exact OrthogonalChartBalls.same_radius σ f T Q (T.continuous.measurable.comp hf) (Q.continuous.measurable.comp hf)
    (fun x=>(hT x).symm) r A h y
#print axioms exists_chart
#print axioms tube
end ConditionalPowers.RawTransverseChart
