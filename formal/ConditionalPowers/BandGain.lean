import ConditionalPowers.BandModes
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The low-frequency derivative loss and the transverse gain
combine to the local band power M^(-β/2), not to a mere o(1). -/
noncomputable section
namespace ConditionalPowers.BandGain

open MeasureTheory Filter Set OperatorDecay BandModes
open scoped ENNReal Topology
variable {Z U I : Type*} [Fintype I] [MeasurableSpace Z] [MeasurableSpace U]

theorem exact_modal_rate {M : ℝ} (hM : 0<M) (β : ℝ) (q : ℕ → ℝ)
    (hq : ∀ i,0≤q i) :
    ENNReal.ofReal (M^(-β)) *
      (∑' i, ENNReal.ofReal (Real.sqrt ((q i)^2*M^(β/2))))^2 =
      ENNReal.ofReal (M^(-β/2)) * (∑' i, ENNReal.ofReal (q i))^2 := by
  have hs (i : ℕ) : Real.sqrt ((q i)^2*M^(β/2)) = q i*M^(β/4) := by
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (hq i),Real.sqrt_eq_rpow,← Real.rpow_mul hM.le]
    congr 2
    ring
  simp_rw [hs,ENNReal.ofReal_mul (hq _)]
  rw [ENNReal.tsum_mul_right,mul_pow,← ENNReal.ofReal_pow (by positivity)]
  rw [← Real.rpow_natCast, ← Real.rpow_mul hM.le]
  simp only [Nat.cast_ofNat]
  rw [show β/4*(2:ℝ)=β/2 by ring]
  calc
    _ = (ENNReal.ofReal (M^(-β))*ENNReal.ofReal (M^(β/2))) *
      (∑' i, ENNReal.ofReal (q i))^2 := by ac_rfl
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity),← Real.rpow_add hM,
        show -β+β/2= -β/2 by ring]

/-- Absolute mode convergence plus summable square-root budgets
delivers the quantitative band gain under the two actual product
measures, for the phase expansion itself. -/
theorem integrated_series_scale
    (ν : Measure Z) (ω : Measure U)
    [SFinite ν] [SFinite ω] (p : I → ℝ) (hp : ∀ i,0≤p i) (hp1 : ∑ i,p i≤1)
    (K : Z → U → I → ℂ) (c : ℕ → I → Z → ℂ) (χ : ℕ → U → ℂ)
    (hχ : ∀ n u, ‖χ n u‖=1) {M : ℝ} (hM : 0<M) (β : ℝ)
    (q : ℕ → ℝ) (hq : ∀ n, 0≤q n)
    (hOp : ∀ᵐ z ∂ν, ∀ f : I → ℂ,
      (∫ u, ‖applyKernel p (K z) f u‖^2 ∂ω) ≤ M^(-β)*sigma p f)
    (hc : ∀ n i, Integrable (fun z=>‖c n i z‖^2) ν)
    (hB : ∀ n i, (∫ z, ‖c n i z‖^2 ∂ν) ≤ (q n)^2*M^(β/2))
    (hI : ∀ n, Integrable (fun x => ‖mode p K c χ n x‖^2) (ν.prod ω))
    (hm : ∀ n, AEStronglyMeasurable (mode p K c χ n) (ν.prod ω))
    (F : Z×U → ℂ)
    (hlim : ∀ᵐ x ∂ν.prod ω,
      Tendsto (fun N : ℕ=>∑ n∈Finset.range N, mode p K c χ n x) atTop (𝓝 (F x))) :
    (∫⁻ x, ENNReal.ofReal (‖F x‖^2) ∂ν.prod ω) ≤
      ENNReal.ofReal (M^(-β/2))*(∑' n, ENNReal.ofReal (q n))^2 := by
  have h := integrated_series ν ω p hp hp1 K c χ hχ
    (γ:=M^(-β)) (by positivity)
    (fun n => (q n)^2 * M^(β/2)) (fun _ => by positivity) hOp hc hB hI hm F hlim
  exact h.trans_eq (exact_modal_rate hM β q hq)

end ConditionalPowers.BandGain
