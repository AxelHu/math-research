import ConditionalPowers.PhysicalBandDensity
import ConditionalPowers.RawCylinderBand
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal
namespace ConditionalPowers.EventualCylinderDensity
open PhysicalBandDensity BandDeletion RawCylinderBand

theorem promote (b q : ℕ → ℝ≥0∞) (hfin : ∀ n, b n ≠ ∞) (hq : ∀ n, q n ≠ 0 ∧ q n ≠ ∞)
    (A : ℝ≥0) (h : ∀ᶠ n in atTop, b n ≤ A*q n) :
    ∃ A' : ℝ≥0, ∀ n, b n ≤ A'*q n := by
  classical
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  let p (n : ℕ) := (b n/q n).toNNReal
  let K := A + ∑ n ∈ Finset.range N,p n
  refine ⟨K,fun n => ?_⟩
  by_cases hn : N≤n
  · exact (hN n hn).trans (mul_le_mul_left (by exact_mod_cast le_self_add (a:=A) (b:=∑ i ∈ Finset.range N,p i)) _)
  · have hq0 := hq n
    have hf := ENNReal.div_ne_top (hfin n) hq0.1
    have hp : (p n:ℝ≥0∞) = b n/q n := ENNReal.coe_toNNReal hf
    have hk : p n ≤ K := (Finset.single_le_sum (f:=p) (fun i _ => zero_le _) (Finset.mem_range.mpr (lt_of_not_ge hn))).trans
      (le_add_self (a:=∑ i ∈ Finset.range N,p i) (b:=A))
    calc
      _ = (b n/q n)*q n := (ENNReal.div_mul_cancel hq0.1 hq0.2).symm
      _ ≤ _ := mul_le_mul_left (by rw [← hp]; exact_mod_cast hk) _

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]

theorem data (φ : SchwartzMap V ℝ) (hone : ∫ x,φ x=1) (μ : Measure V)
    [IsFiniteMeasure μ] [μ.WeaklyRegular] (c : ℝ) (hc : 0<c) (A : ℝ≥0)
    (hg : ∀ᶠ n : ℕ in atTop, bandNorm (delta φ ((2:ℝ)^n)) μ ≤ (A:ℝ≥0∞)*((2:ℝ≥0∞)^n)^(-c)) :
    Regular μ ∧ μ=volume.withDensity (fun y => ENNReal.ofReal ((μ.rnDeriv volume y).toReal)) ∧
      ∀ᵐ y ∂volume, Tendsto (fun n : ℕ => SchwartzLowPass.smooth φ ((2:ℝ)^n) μ y) atTop (nhds ((μ.rnDeriv volume y).toReal)) := by
  have hfin (n : ℕ) : bandNorm (delta φ ((2:ℝ)^n)) μ ≠ ∞ := by
    rw [delta_eq φ μ (by positivity)]
    exact ((SchwartzBounds.smooth_integrable φ μ (by positivity)).sub
      (SchwartzBounds.smooth_integrable φ μ (by positivity))).hasFiniteIntegral.ne
  obtain ⟨K,hK⟩ := promote _ _ hfin (fun n => ⟨by simp [ENNReal.rpow_eq_zero_iff],
    ENNReal.rpow_ne_top_of_ne_zero (by positivity) (by finiteness)⟩) A hg
  exact data_of_gain φ hone μ c hc K hK

theorem eventual (φ : SchwartzMap V ℝ) (hone : ∫ x,φ x=1) (μ : Measure V)
    [IsFiniteMeasure μ] [μ.WeaklyRegular] (c : ℝ) (hc : 0<c) (A : ℝ≥0)
    (hg : ∀ᶠ n : ℕ in atTop, bandNorm (delta φ ((2:ℝ)^n)) μ ≤ (A:ℝ≥0∞)*((2:ℝ≥0∞)^n)^(-c)) :
    Regular μ := (data φ hone μ c hc A hg).1
end ConditionalPowers.EventualCylinderDensity
