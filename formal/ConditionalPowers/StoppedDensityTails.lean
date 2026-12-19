import ConditionalPowers.CylinderGain
import ConditionalPowers.TransferCriterion
import ConditionalPowers.WeightedBandTail
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace ConditionalPowers.StoppedDensityTails
open TransferStops CylinderGain RawCylinderBand PhysicalBandDensity SchwartzLowPass BandDeletion OrdinaryStop
variable {I : Type*} [Fintype I] [DecidableEq I] {A : I→Type*}
  [∀ i,Fintype (A i)] [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

def cutoffIndex (ε : ℝ) (j₀ n : ℕ) : ℕ := max j₀ ⌈(1+ε)*n/Real.log 2⌉₊

theorem cutoff_ge (ε : ℝ) (hε : 0 < ε) (j₀ n : ℕ) : n ≤ cutoffIndex ε j₀ n := by
  apply le_trans _ (le_max_right _ _)
  have hl := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hlog : Real.log 2 ≤ 1+ε := by linarith [Real.log_two_lt_d9]
  have hn : (n:ℝ) ≤ (1+ε)*n/Real.log 2 := (le_div_iff₀ hl).mpr (by
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg n))
  exact_mod_cast hn.trans (Nat.le_ceil _)

theorem raw_tails (μ : Measure (Addr A)) [IsFiniteMeasure μ] (F : Addr A→V) (hF : Measurable F)
    (d : ∀ i,A i→ℝ) (pad : ∀ i,A i) (N : ℕ→I→ℕ) (hN : ∀ (n : ℕ) i x,(n:ℝ)≤elapsed (d i) x (N n i))
    (φ : SchwartzMap V ℝ) (hone : ∫ x,φ x=1) (ε δ : ℝ) (hε : 0<ε) (hδ : δ≤ε/(2+2*ε))
    (hg : HasGain μ F d pad φ δ) :
    let ν₀ := fun (n : ℕ) (w : Words A (N n)) => restrictedObs μ F (read d (fun _ => n) (N n) (hN n) pad) w
    ∃ j₀ : ℕ, (∀ n w, ν₀ n w=volume.withDensity
      (fun y => ENNReal.ofReal (((ν₀ n w).rnDeriv volume y).toReal))) ∧
      (∑' n : ℕ, ∑ w : Words A (N n), 2*(∫⁻ y, ‖((ν₀ n w).rnDeriv volume y).toReal -
        smooth φ ((2:ℝ)^(cutoffIndex ε j₀ n)) (ν₀ n w) y‖ₑ)) ≠ ⊤ := by
  classical
  dsimp only []
  let ν := fun (n : ℕ) (w : Words A (N n)) => restrictedObs μ F (read d (fun _ => n) (N n) (hN n) pad) w
  letI (n : ℕ) (w : Words A (N n)) : IsFiniteMeasure (ν n w) := by dsimp [ν,restrictedObs]; infer_instance
  obtain ⟨c,C,U,K,hK,hc,hU,hgain⟩ := hg
  obtain ⟨j₀,hj₀⟩ := eventually_atTop.1 hgain
  let L := cutoffIndex ε j₀
  let E := fun (n j : ℕ) => ∑ w : Words A (N n), bandNorm (delta φ ((2:ℝ)^j)) (ν n w)
  have hagg (n j : ℕ) (hj : L n ≤ j) : E n j ≤ (C:ℝ≥0∞)*((2:ℝ≥0∞)^j)^(-c) := by
    have hpos : 0 < (2:ℝ)^j := by positivity
    have hm : Measurable (delta φ ((2:ℝ)^j)) := Complex.continuous_ofReal.measurable.comp
      ((continuous_kernel φ _).sub (continuous_kernel φ _)).measurable
    have hb (x : V) : ‖delta φ ((2:ℝ)^j) x‖ ≤ ((2*(2:ℝ)^j)^Module.finrank ℝ V+
        ((2:ℝ)^j)^Module.finrank ℝ V)* SchwartzMap.seminorm ℝ 0 0 φ := by
      rw [delta,Complex.norm_real]
      exact (norm_sub_le _ _).trans ((add_le_add (kernel_bound φ _ (by positivity) _) (kernel_bound φ _ hpos.le _)).trans_eq (by ring))
    exact TransferCriterion.above_cutoff μ F hF d ε hε U (fun u hu => ⟨(hU u hu).1.le,(hU u hu).2.2.trans hδ⟩)
      n j ((le_max_right _ _).trans hj) (N n) (hN n) (K j) (hK j) pad _ hm _ hb _ (hj₀ j ((le_max_left _ _).trans hj))
  have hdata (n : ℕ) (w : Words A (N n)) := EventualCylinderDensity.data φ hone (ν n w) c hc C
    (show ∀ᶠ j : ℕ in atTop, bandNorm (delta φ ((2:ℝ)^j)) (ν n w) ≤ (C:ℝ≥0∞)*((2:ℝ≥0∞)^j)^(-c) by
      filter_upwards [eventually_ge_atTop (L n)] with j hj
      exact (Finset.single_le_sum (f:=fun w => bandNorm (delta φ ((2:ℝ)^j)) (ν n w))
        (fun _ _ => zero_le _) (Finset.mem_univ w)).trans (hagg n j hj))
  refine ⟨j₀,fun n w => (hdata n w).2.1,?_⟩
  have he := WeightedBandTail.weighted_smoothing_errors_ne_top (volume:Measure V)
    (fun n => Words A (N n)) (fun n w y => ((ν n w).rnDeriv volume y).toReal)
    (fun n w j => smooth φ ((2:ℝ)^j) (ν n w)) (fun _ _ => 1) L (cutoff_ge _ hε _)
    (fun n w j => (SchwartzBounds.smooth_integrable φ (ν n w) (by positivity)).aestronglyMeasurable.aemeasurable)
    (fun n w => (hdata n w).2.2) (K:=2*(C:ℝ≥0∞)) (by finiteness) (BandLimit.decay_lt_one hc) (by
      intro n j hj
      simp only [ENNReal.coe_one,mul_one]
      have hh := mul_le_mul_right (hagg n j hj) (2:ℝ≥0∞)
      simp only [E,Finset.mul_sum,delta_eq φ _ (by positivity : 0<(2:ℝ)^j),
        BandLimit.band_decay_power,← mul_assoc] at hh
      simpa only [pow_succ'] using hh)
  simpa only [ENNReal.coe_one,mul_one] using he
end ConditionalPowers.StoppedDensityTails
