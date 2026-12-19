import ConditionalPowers.StoppedDensityTails
import ConditionalPowers.NormalizeDensity
import Mathlib.Tactic

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal NNReal
namespace ConditionalPowers.StoppedCutoffs
open TransferStops RawCylinderBand OrdinaryStop SchwartzLowPass CylinderGain
  PhysicalBandDensity StoppedDensityTails NormalizeDensity

theorem growth {ε : ℝ} (hε : 0<ε) (k j₀ n : ℕ) :
    ((2:ℝ)^(cutoffIndex ε j₀ n))^k ≤
      Real.exp ((k:ℝ)*(j₀+1)*Real.log 2)*Real.exp ((k:ℝ)*(1+ε)*n) := by
  have hl : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hp : 0≤(1+ε)*(n:ℝ)/Real.log 2 := by positivity
  have hn : (cutoffIndex ε j₀ n : ℝ) ≤ (j₀:ℝ)+1+(1+ε)*n/Real.log 2 := by
    rw [cutoffIndex,Nat.cast_max]
    apply max_le
    · linarith
    · linarith [Nat.ceil_lt_add_one hp,Nat.cast_nonneg (α:=ℝ) j₀]
  have h := mul_le_mul_of_nonneg_right hn hl.le
  have he : (cutoffIndex ε j₀ n : ℝ)*Real.log 2 ≤ ((j₀:ℝ)+1)*Real.log 2+(1+ε)*n := by
    simpa only [add_mul,div_mul_cancel₀ _ hl.ne'] using h
  rw [←Real.exp_log (by norm_num : (0:ℝ)<2)] at ⊢
  simp only [Real.log_exp]
  rw [←Real.exp_nat_mul,←Real.exp_nat_mul,←Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) k)]

variable {I : Type*} [Fintype I] [DecidableEq I] {A : I→Type*}
  [∀ i,Fintype (A i)] [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The actual finite-list bound supplies all three analytic data for the
conditional-dimension step: the normalized stopped laws, summable
probability-weighted L¹ errors, and a uniform exponential envelope. -/
theorem data (μ : Measure (Addr A)) [IsFiniteMeasure μ] (F : Addr A→V) (hF : Measurable F)
    (d : ∀ i,A i→ℝ) (pad : ∀ i,A i) (N : ℕ→I→ℕ)
    (hN : ∀ (n : ℕ) i x,(n:ℝ)≤elapsed (d i) x (N n i))
    (φ : SchwartzMap V ℝ) (hone : ∫ x,φ x=1) (ε δ : ℝ) (hε : 0<ε) (hδ : δ≤ε/(2+2*ε))
    (hg : HasGain μ F d pad φ δ) :
    let ν := fun (n : ℕ) (w : Words A (N n)) => restrictedObs μ F (read d (fun _ => n) (N n) (hN n) pad) w
    ∃ j₀ : ℕ, ∃ B : ℝ, 0<B ∧
      (∀ n w, ν n w=volume.withDensity (fun y => ν n w univ*ENNReal.ofReal (density (ν n w) y))) ∧
      (∀ n w y, 2*low φ ((2:ℝ)^(cutoffIndex ε j₀ n)) (ν n w) y ≤
        B*Real.exp ((Module.finrank ℝ V:ℝ)*(1+ε)*n)) ∧
      (∑' n : ℕ, ∑ w : Words A (N n), 2*(ν n w univ)*(∫⁻ y, ‖density (ν n w) y -
        low φ ((2:ℝ)^(cutoffIndex ε j₀ n)) (ν n w) y‖ₑ)) ≠ ⊤ := by
  dsimp only []
  let ν := fun (n : ℕ) (w : Words A (N n)) => restrictedObs μ F (read d (fun _ => n) (N n) (hN n) pad) w
  letI (n : ℕ) (w : Words A (N n)) : IsFiniteMeasure (ν n w) := by dsimp [ν,restrictedObs]; infer_instance
  obtain ⟨j₀,hl,ht⟩ := raw_tails μ F hF d pad N hN φ hone ε δ hε hδ hg
  let k := Module.finrank ℝ V
  let M := SchwartzMap.seminorm ℝ 0 0 φ
  let E := Real.exp ((k:ℝ)*(j₀+1)*Real.log 2)
  have hM : 0 ≤ M := apply_nonneg _ _
  have hE : 0<E := Real.exp_pos _
  refine ⟨j₀,1+2*M*E,by positivity,fun n w => law (ν n w) (hl n w),?_,?_⟩
  · intro n w y
    have h := low_bound φ (ν n w) (by positivity : 0<(2:ℝ)^(cutoffIndex ε j₀ n)) y
    calc
      _ ≤ 2*(M*(((2:ℝ)^(cutoffIndex ε j₀ n))^k)) := by linarith only [h]
      _ ≤ 2*(M*(E*Real.exp ((k:ℝ)*(1+ε)*n))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (growth hε k _ _) hM) (by norm_num)
      _ ≤ _ := by dsimp only [k] at *; nlinarith only [Real.exp_pos ((k:ℝ)*(1+ε)*n)]
  · apply ne_top_of_le_ne_top ht
    apply ENNReal.tsum_le_tsum
    intro n
    apply Finset.sum_le_sum
    intro w _
    rw [mul_assoc]
    exact mul_le_mul_right (error_le φ (ν n w) _) 2

#print axioms data
end ConditionalPowers.StoppedCutoffs
