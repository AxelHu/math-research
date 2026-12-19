import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! A polynomially growing frequency ball costs no exponential rate. -/
noncomputable section
namespace PeakFlat.AnnulusVolumeDecay
open Module MeasureTheory Metric Filter Topology
open scoped ENNReal
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Nontrivial V] [MeasurableSpace V] [BorelSpace V]

theorem real_volume_closedBall_scale {R : ℝ} (hR : 0≤R) :
    (volume : Measure V).real (closedBall (0:V) R)=
      R^finrank ℝ V*(volume : Measure V).real (closedBall (0:V) 1) := by
  simp only [measureReal_def,InnerProductSpace.volume_closedBall,ENNReal.ofReal_one,one_pow,
    one_mul,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hR]

theorem sqrt_volume_times_rpow_tendsto_zero {q c K : ℝ}
    (hq : 0<q) (hq₁ : q<1) (hc : 0<c) (hK : 0≤K) :
    Tendsto (fun m : ℕ=>(volume : Measure V).real
      (closedBall (0:V) (K*Real.sqrt (m+1)))*q^(c*(m+1))) atTop (𝓝 0) := by
  let d := finrank ℝ V
  let C := K^d*(volume : Measure V).real (closedBall (0:V) 1)
  let β := -(Real.log q*c)
  have hβ : 0<β := neg_pos.mpr (mul_neg_of_neg_of_pos (Real.log_neg hq hq₁) hc)
  have hN : Tendsto (fun m : ℕ=>(m:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hLimit : Tendsto (fun m : ℕ=>C*((m:ℝ)+1)^d*Real.exp (-β*((m:ℝ)+1))) atTop (𝓝 0) := by
    have H := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero d β hβ).comp hN
    simpa only [Function.comp_apply,Real.rpow_natCast,mul_assoc,mul_zero] using H.const_mul C
  apply squeeze_zero (fun n=>mul_nonneg measureReal_nonneg (Real.rpow_nonneg hq.le _)) ?_ hLimit
  intro m
  have hm : 1≤(m:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hM : Real.sqrt ((m:ℝ)+1)≤(m:ℝ)+1 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by nlinarith only [hm,sq_nonneg ((m:ℝ)+1-1)]⟩
  rw [real_volume_closedBall_scale (by positivity),Real.rpow_def_of_pos hq]
  have hE : Real.exp (Real.log q*(c*((m:ℝ)+1)))=Real.exp (-β*((m:ℝ)+1)) := by
    congr 1
    dsimp [β]
    ring
  rw [hE]
  have hrad : (K*Real.sqrt ((m:ℝ)+1))^d≤(K*((m:ℝ)+1))^d :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hM hK) _
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrad measureReal_nonneg)
    (Real.exp_pos _).le).trans_eq (by dsimp [C]; rw [mul_pow]; ring)


theorem sqrt_volume_times_rpow_real_tendsto_zero {q c K : ℝ}
    (hq : 0<q) (hq₁ : q<1) (hc : 0<c) (hK : 0≤K) :
    Tendsto (fun m : ℝ=>(volume : Measure V).real
      (closedBall (0:V) (K*Real.sqrt m))*q^(c*m)) atTop (𝓝 0) := by
  let d := finrank ℝ V
  let C := K^d*(volume : Measure V).real (closedBall (0:V) 1)
  let β := -(Real.log q*c)
  have hβ : 0<β := neg_pos.mpr (mul_neg_of_neg_of_pos (Real.log_neg hq hq₁) hc)
  have hLimit : Tendsto (fun m : ℝ=>C*(m^d)*Real.exp (-β*m)) atTop (𝓝 0) := by
    have H := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero d β hβ
    simpa only [Real.rpow_natCast,mul_assoc,mul_zero] using H.const_mul C
  apply squeeze_zero' (Eventually.of_forall (fun n=>mul_nonneg measureReal_nonneg (Real.rpow_nonneg hq.le _))) ?_ hLimit
  filter_upwards [eventually_ge_atTop (1:ℝ)] with m hm
  have hM : Real.sqrt m≤m := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨zero_le_one.trans hm,by nlinarith only [hm,sq_nonneg (m-1)]⟩
  rw [real_volume_closedBall_scale (by positivity),Real.rpow_def_of_pos hq]
  have hE : Real.exp (Real.log q*(c*m))=Real.exp (-β*m) := by
    congr 1
    dsimp [β]
    ring
  rw [hE]
  have hrad : (K*Real.sqrt m)^d≤(K*m)^d :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hM hK) _
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrad measureReal_nonneg)
    (Real.exp_pos _).le).trans_eq (by dsimp [C]; rw [mul_pow]; ring)

#print axioms sqrt_volume_times_rpow_tendsto_zero
end PeakFlat.AnnulusVolumeDecay
