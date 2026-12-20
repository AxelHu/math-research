import SliceOscillations.Spectrum.Dyadic

/-! Divergence of the dyadic square-root modulus is stronger than the
failure of each superlinear power estimate. It survives restriction to a band. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Spectrum.ShellEnergy

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Real PerfectSupport Dyadic

def score (U : Set Torus) (τ : ℕ → Torus) (r : ℕ) :=
  Real.sqrt (2 * 2^r * Loss.drop U (τ r))

variable {τ : ℕ → Torus}

theorem shell (U : Set Torus) (w : ∀ n, τ n ∈ window n) {s : Finset ℤ} {r : ℕ}
    (h : ∀ j ∈ s, level j = r) (z : 0 ∉ s) :
    ∑ j ∈ s, amplitudes U j ≤ score U τ r := by
  have a : ∑ j ∈ s, amplitudes U j ^ 2 ≤ Loss.drop U (τ r) := by
    apply le_trans _ (Loss.subsum _ _ s)
    refine Finset.sum_le_sum fun j u => ?_
    exact le_mul_of_one_le_right (sq_nonneg _) (price (h j u) (fun e => z (e ▸ u)) (w r))
  have b : (∑ j ∈ s, amplitudes U j)^2 ≤
      (s.card:ℝ) * ∑ j ∈ s, amplitudes U j ^ 2 := by
    simpa only [one_pow,one_mul,Finset.sum_const,nsmul_eq_mul,mul_one] using
      Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (amplitudes U)
  have c : (s.card:ℝ) ≤ 2 * 2^r := by exact_mod_cast capacity h z
  exact Real.le_sqrt_of_sq_le (b.trans (mul_le_mul c a (Finset.sum_nonneg
    (fun _ _ => sq_nonneg _)) (by positivity)))

theorem finite (U : Set Torus) (w : ∀ n, τ n ∈ window n) (s : Finset ℤ) (z : 0 ∉ s) :
    (∑ j ∈ s, amplitudes U j) ≤ ∑ r ∈ s.image level, score U τ r := by
  have h : ∀ j ∈ s, level j ∈ s.image level := fun _ a => Finset.mem_image_of_mem _ a
  rw [← Finset.sum_fiberwise_of_maps_to h]
  refine Finset.sum_le_sum fun r _ => shell _ w (fun j u => (Finset.mem_filter.mp u).2) ?_
  exact fun v => z (Finset.mem_filter.mp v).1

theorem divergent {U : Set Torus} (h : ¬ Summable (amplitudes U)) (w : ∀ n, τ n ∈ window n) :
    ¬ Summable (score U τ) := by
  intro a
  apply h
  apply summable_of_sum_le (Loss.nonneg U) (c := ∑' r, score U τ r)
  intro s
  have e : (∑ j ∈ s.erase 0, amplitudes U j) = ∑ j ∈ s, amplitudes U j := by
    by_cases p : (0:ℤ) ∈ s
    · simpa only [Loss.zero,add_zero] using Finset.sum_erase_add _ (amplitudes U) p
    rw [Finset.erase_eq_of_notMem p]
  rw [← e]
  exact (finite U w _ (Finset.notMem_erase _ _)).trans
    (a.sum_le_tsum _ (fun _ _ => Real.sqrt_nonneg _))

end SliceOscillations.Spectrum.ShellEnergy
