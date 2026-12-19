import MultiplicativeConvolutions.FourierSmallBallEnergy
import MultiplicativeConvolutions.CalendarGeometryHit
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Turn the actual coordinate rectangle estimate at logarithmic depth into Euclidean Fourier energy with its exact exceptional exponent. -/
noncomputable section
namespace MultiplicativeConvolutions.CoordinateBallEnergy
open Set Filter MeasureTheory Metric
open MultiplicativeConvolutions.CalendarGeometryHit MultiplicativeConvolutions.FourierSmallBallEnergy
open scoped ENNReal
variable {J : Type*} [Fintype J]
def eucl (y : J→ℝ) : EuclideanSpace ℝ J := WithLp.toLp 2 y
omit [Fintype J] in
theorem continuous_eucl : Continuous (eucl (J:=J)) := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : J=>ℝ)).symm.continuous
theorem ball_from_rectangle (μ : Measure (J→ℝ)) {R : ℝ} (hR : 0<R) {M : ℝ≥0∞}
    (h : ∀ y,μ {z | coordinateHit (Real.log R) y z}≤M) (x : EuclideanSpace ℝ J) :
    μ.map eucl (ball x R⁻¹)≤M := by
  rw [Measure.map_apply continuous_eucl.measurable isOpen_ball.measurableSet]
  refine (measure_mono (t:={z | coordinateHit (Real.log R) (fun j=>x j) z}) ?_).trans (h _)
  intro z hz j
  have hn : ‖eucl z-x‖<R⁻¹:=by simpa only [mem_preimage,mem_ball,dist_eq_norm] using hz
  have hj := PiLp.norm_apply_le (eucl z-x) j
  rw [Real.exp_neg,Real.exp_log hR]
  exact hj.trans hn.le

theorem energy_power (A : ℝ) : ∃ C : ℝ,0≤C ∧ ∀ (μ : Measure (J→ℝ)) [IsFiniteMeasure μ],
    μ univ≤1 → ∀ {R ε : ℝ},0<R→ (∀ y,μ {z | coordinateHit (Real.log R) y z}≤ENNReal.ofReal (R^(-((Fintype.card J:ℝ)-ε)))) →
    (∫⁻ ξ in closedBall (0:EuclideanSpace ℝ J) (A*R),ENNReal.ofReal (‖NormSquareFourier.charFun (μ.map eucl) ξ‖^2)) ≤
      ENNReal.ofReal (C*R^ε) := by
  obtain ⟨C,hC,h⟩:=actual_fourier_small_ball_energy (V:=EuclideanSpace ℝ J) A
  refine ⟨C.toReal,ENNReal.toReal_nonneg,?_⟩
  intro μ _ hmass R ε hR hrect
  have H:=h (μ.map eucl) (inv_pos.mpr hR) (ball_from_rectangle μ hR hrect)
  rw [div_inv_eq_mul,inv_inv,finrank_euclideanSpace,Measure.map_apply_of_aemeasurable continuous_eucl.measurable.aemeasurable MeasurableSet.univ,preimage_univ] at H
  refine H.trans ((mul_le_of_le_one_right' hmass).trans ?_)
  rw [←ENNReal.ofReal_toReal hC.ne,←ENNReal.ofReal_pow hR.le,←ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ←ENNReal.ofReal_mul (mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hR.le _)),mul_assoc,
    ←Real.rpow_natCast,←Real.rpow_add hR]
  rw [show (Fintype.card J:ℝ)+ -((Fintype.card J:ℝ)-ε)=ε by ring]
  rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
end MultiplicativeConvolutions.CoordinateBallEnergy
