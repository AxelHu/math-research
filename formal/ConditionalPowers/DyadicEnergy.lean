import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.MetricSpace.Basic

/-! Positive kernel row estimates from dyadic enlargement and decay.
These are the shell estimates used with a Fourier majorant. -/
namespace ConditionalPowers.DyadicEnergy
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

omit [MeasurableSpace X] [BorelSpace X] in
/-- Dyadic radii exhaust any metric space. -/
theorem exists_dyadic_ball (z x : X) {r : ℝ} (hr : 0<r) :
    ∃ n : ℕ, x ∈ closedBall z (r*(2:ℝ)^n) := by
  have hPow : Tendsto (fun n : ℕ => r*(2:ℝ)^n) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1<(2:ℝ))).const_mul_atTop hr
  have hEv : ∀ᶠ n : ℕ in atTop, dist x z ≤ r*(2:ℝ)^n :=
    hPow.eventually (eventually_ge_atTop _)
  obtain ⟨n,hn⟩ := hEv.exists
  exact ⟨n,mem_closedBall.mpr hn⟩

/-- Integrate a positive kernel with dyadic decay against a local
ball-mass bound. A geometric decay ratio times the enlargement
growth factor strictly below one gives the exact geometric budget. -/
theorem lintegral_kernel_shell (μ : Measure X) (K : X → ℝ≥0∞) (z : X) {r : ℝ} (hr : 0<r)
    {C A q b : ℝ≥0∞}
    (hMass : ∀ n : ℕ, μ (closedBall z (r*(2:ℝ)^n)) ≤ A*b^n)
    (hK : ∀ x, K x ≤ C)
    (hDecay : ∀ n : ℕ, ∀ x ∉ closedBall z (r*(2:ℝ)^n), K x ≤ C*q^(n+1)) :
    (∫⁻ x, K x ∂μ) ≤ C*A*(1-q*b)⁻¹ := by
  let D (n : ℕ) : Set X := closedBall z (r*(2:ℝ)^n)
  let v (n : ℕ) : X → ℝ≥0∞ := (D n).indicator (fun _=> C*q^n)
  have hV (n : ℕ) : Measurable (v n) := measurable_const.indicator isClosed_closedBall.measurableSet
  have hpoint (x : X) : K x ≤ ∑' n, v n x := by
    classical
    let ex : ∃ n : ℕ, x ∈ D n := exists_dyadic_ball z x hr
    let n := Nat.find ex
    have hx : x∈D n := Nat.find_spec ex
    have h : K x ≤ C*q^n := by
      rcases Nat.eq_zero_or_pos n with h0|hn
      · simpa only [h0,pow_zero,mul_one] using hK x
      · let m := n-1
        have hm : m<n := by dsimp [m]; omega
        have he : m+1=n := by dsimp [m]; omega
        simpa only [he] using hDecay m x (Nat.find_min ex hm)
    have hEq : v n x = C*q^n := by simp only [v,Set.indicator_of_mem hx]
    exact (h.trans_eq hEq.symm).trans (ENNReal.le_tsum n)
  calc
    _ ≤ ∫⁻ x, ∑' n, v n x ∂μ := lintegral_mono hpoint
    _ = ∑' n, ∫⁻ x, v n x ∂μ := lintegral_tsum fun n => (hV n).aemeasurable
    _ ≤ ∑' n : ℕ, (C*A)*(q*b)^n := by
      apply ENNReal.tsum_le_tsum
      intro n
      change (∫⁻ x, (D n).indicator (fun _=>C*q^n) x ∂μ) ≤ (C*A)*(q*b)^n
      rw [lintegral_indicator_const isClosed_closedBall.measurableSet]
      refine (mul_le_mul_right (hMass n) _).trans_eq ?_
      rw [mul_pow]
      ac_rfl
    _ = _ := by rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric]

open scoped BigOperators
variable {I : Type*} [Fintype I]

/-- Atomic law of a finite weighted family. Labels may collide. -/
noncomputable def atomic (p : I → ℝ≥0∞) (Z : I → X) : Measure X :=
  ∑ i, p i • Measure.dirac (Z i)

/-- The pair bound uses the ball cap on the physical atomic law,
not on the set of labels. Thus labels at the same point contribute
their combined mass. -/
theorem atomic_pair_energy (p : I → ℝ≥0∞) (Z : I → X) (K : X → X → ℝ≥0∞)
    {r : ℝ} (hr : 0<r) {C A q b : ℝ≥0∞} (hProb : ∑ i,p i ≤ 1)
    (hMass : ∀ z n, atomic p Z (closedBall z (r*(2:ℝ)^n)) ≤ A*b^n)
    (hK : ∀ z x, K z x ≤ C)
    (hDecay : ∀ z, ∀ n : ℕ, ∀ x ∉ closedBall z (r*(2:ℝ)^n), K z x ≤ C*q^(n+1)) :
    ∑ i, ∑ j, p i*p j*K (Z i) (Z j) ≤ C*A*(1-q*b)⁻¹ := by
  have row (i : I) : ∑ j, p j*K (Z i) (Z j) ≤ C*A*(1-q*b)⁻¹ := by
    have eq : (∫⁻ x, K (Z i) x ∂(atomic p Z)) = ∑ j, p j*K (Z i) (Z j) := by
      rw [atomic,lintegral_finset_sum_measure]
      simp only [lintegral_smul_measure,lintegral_dirac,smul_eq_mul]
    rw [← eq]
    exact lintegral_kernel_shell (atomic p Z) (K (Z i)) (Z i) hr (hMass (Z i)) (hK (Z i))
      (hDecay (Z i))
  calc
    _ = ∑ i, p i * (∑ j, p j*K (Z i) (Z j)) := by
      simp only [Finset.mul_sum,mul_assoc]
    _ ≤ ∑ i, p i * (C*A*(1-q*b)⁻¹) := Finset.sum_le_sum fun i _ =>
      mul_le_mul_right (row i) _
    _ = (∑ i,p i)*(C*A*(1-q*b)⁻¹) := (Finset.sum_mul _ _ _).symm
    _ ≤ 1*(C*A*(1-q*b)⁻¹) := mul_le_mul_left hProb _
    _ = _ := one_mul _

end ConditionalPowers.DyadicEnergy
