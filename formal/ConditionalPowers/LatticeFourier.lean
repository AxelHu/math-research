import ConditionalPowers.LatticePeriodization
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! On any fundamental parameter cell, the coefficient of the
genuine periodization is the Euclidean Fourier coefficient at the
dual-lattice frequency. -/
noncomputable section
namespace ConditionalPowers.LatticeFourier
open MeasureTheory Set GaussianPairs LatticePeriodization
open scoped FourierTransform ENNReal
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]

omit [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
theorem lattice_wave_invariant (L : Submodule ℤ W) (w : W)
    (h : ∀ z : L, wave w (z:W) = 1) (z : L) (x : W) :
    wave w (x+(z:W)) = wave w x := by
  have E := map_mul (char w) (Multiplicative.ofAdd x) (Multiplicative.ofAdd (z:W))
  change wave w (x+(z:W)) = wave w x * wave w (z:W) at E
  rw [E,h,mul_one]

/-- Equality of the actual periodized and ordinary coefficients.
Tonelli controls the sum of norms before Bochner Fubini is used. -/
theorem periodized_coefficient (L : Submodule ℤ W) [Countable L] (S : Set W)
    (hS : IsAddFundamentalDomain L S (volume : Measure W))
    (g : SchwartzMap W ℂ) (w : W) (h : ∀ z : L, wave w (z:W)=1) :
    (∫ x in S, wave w x * periodize L g x) = 𝓕 (g : W→ℂ) w := by
  let aL : AddAction L W := inferInstance
  have mV : @MeasurableConstVAdd L W aL.toVAdd _ := ⟨fun z => by
    change Measurable (fun x : W => (z:W)+x)
    exact (continuous_const.add continuous_id).measurable⟩
  have mI : @VAddInvariantMeasure L W aL.toVAdd _ (volume : Measure W) :=
    ⟨fun z s hs => by
      change volume ((fun x : W => (z:W)+x) ⁻¹' s) = volume s
      exact (measurePreserving_add_left volume (z:W)).measure_preimage hs.nullMeasurableSet⟩
  have hS' : @IsAddFundamentalDomain L W _ aL.toVAdd _ S volume := hS
  let F (z : L) (x : W) := wave w x * g (x+(z:W))
  have hw : Continuous (fun x : W => wave w x) := by unfold wave; fun_prop
  have hF (z : L) : Continuous (F z) := hw.mul (g.continuous.comp (continuous_id.add continuous_const))
  have hSum : (∑' z,∫⁻ x in S, ‖F z x‖ₑ) ≠ ∞ := by
    have e (z : L) (x : W) : ‖F z x‖ₑ = ‖g (z +ᵥ x)‖ₑ := by
      rw [← ofReal_norm_eq_enorm,← ofReal_norm_eq_enorm]
      dsimp only [F]
      rw [norm_mul,wave_norm,one_mul]
      change ENNReal.ofReal ‖g (x+(z:W))‖ = ENNReal.ofReal ‖g ((z:W)+x)‖
      rw [add_comm x]
    simp_rw [e]
    have E := @IsAddFundamentalDomain.lintegral_eq_tsum'' L W _ aL _ S volume mV mI _ hS'
      (fun x : W => ‖g x‖ₑ)
    intro bad
    exact g.integrable.hasFiniteIntegral.ne (E.trans bad)
  have hg : Integrable (fun x : W => wave w x*g x) volume :=
    g.integrable.norm.mono' (hw.mul g.continuous).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by simp [wave_norm])
  calc
    _ = ∫ x in S,∑' z : L, F z x := by
      apply integral_congr_ae
      filter_upwards with x
      exact (tsum_mul_left).symm
    _ = ∑' z : L,∫ x in S,F z x := integral_tsum
      (fun z => (hF z).aestronglyMeasurable) hSum
    _ = ∫ x : W, wave w x*g x := by
      rw [@IsAddFundamentalDomain.integral_eq_tsum'' L W ℂ _ aL _ _ S volume mV mI _ _ hS' _ hg]
      apply tsum_congr
      intro z
      apply integral_congr_ae
      filter_upwards with x
      change F z x = wave w ((z:W)+x)*g ((z:W)+x)
      rw [add_comm (z:W),lattice_wave_invariant L w h]
    _ = _ := by
      have H := ConditionalPowers.TorusSeries.cutoff_box_coefficient
        (g : W→ℂ) univ (fun _ hx => (hx (mem_univ _)).elim) w
      rwa [setIntegral_univ] at H

end ConditionalPowers.LatticeFourier
