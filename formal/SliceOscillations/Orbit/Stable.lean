import SliceOscillations.Orbit.LocalOrbit

/-! A continuous lower test remains effective under small additive
errors in the observed mean-square energy. Only a one-sided error bound is needed. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Orbit.Stable

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Spectrum Distribution Truncation

def cost (x : Torus) (d : ℝ) := Real.sqrt (d / ‖x‖) / ‖x‖

def weighted (V : Set Torus) (x : Torus) (d : ℝ) :=
  V.indicator (fun t => cost t d) x

theorem root {a b r : ℝ} (p : 0 < r) (h : 0 ≤ b) (e : a ≤ b + r^3) :
    Real.sqrt (a/r) / r ≤ Real.sqrt (b/r) / r + 1 := by
  have q : a/r ≤ b/r + r^2 := by
    rw [div_le_iff₀ p,add_mul,div_mul_cancel₀ _ p.ne',← pow_succ]
    exact e
  have z : Real.sqrt (a/r) ≤ Real.sqrt (b/r) + r := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,le_trans q ?_⟩
    rw [add_sq,Real.sq_sqrt (div_nonneg h p.le)]
    exact add_le_add_left (le_add_of_nonneg_right (by positivity)) _
  apply le_trans (div_le_div_of_nonneg_right z p.le)
  rw [add_div,div_self p.ne']

theorem close (U : Set Torus) (n : ℕ) (x : Torus) {d : ℝ} (b : 0 ≤ d)
    (e : Loss.drop U x ≤ d + Truncation.radius n ^ 3) : approx U n x ≤ cost x d + 1 := by
  by_cases h : x = 0
  · simp [h,cost,approx,vanish]
  have p := norm_pos_iff.mpr h
  have upper := pow_le_pow_left₀ (by unfold Truncation.radius; positivity : 0 ≤ Truncation.radius n)
    (show Truncation.radius n ≤ floorDist n x from le_max_right _ _) 3
  have z := root (positive n x) b (le_trans e (add_le_add_right upper _))
  apply le_trans z
  have v : ‖x‖ ≤ floorDist n x := le_max_left _ _
  exact add_le_add_left ((div_le_div_of_nonneg_left (Real.sqrt_nonneg _) p v).trans
    (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left b p v)) p.le)) _

theorem minorant {U V : Set Torus} (h : ¬ Summable (PerfectSupport.amplitudes U))
    (v : V ∈ 𝓝 (0:Torus)) (K : ℝ) :
    ∃ g : Torus → ℝ, Continuous g ∧ K < ErgodicMean.mean volume g ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ x d, 0 ≤ d → Loss.drop U x ≤ d+δ → g x ≤ weighted V x d + 1 := by
  obtain ⟨ε,p,b⟩ := Metric.mem_nhds_iff.mp v
  obtain ⟨m,small⟩ := (Truncation.limit.eventually (gt_mem_nhds p)).exists
  obtain ⟨n,huge⟩ := InfiniteMean.unbounded h (K+ErgodicMean.mean volume (approx U m))
  refine ⟨fun x => approx U n x - approx U m x,
    (Truncation.continuous _ _).sub (Truncation.continuous _ _),?_,
    Truncation.radius n ^ 3,by unfold Truncation.radius; positivity,?_⟩
  · rw [LocalOrbit.continuous_sub (Truncation.continuous _ _) (Truncation.continuous _ _)]
    exact lt_sub_iff_add_lt.mpr huge
  intro x d hz u
  change approx U n x - approx U m x ≤ _
  by_cases mem : x ∈ V
  · rw [weighted,indicator_of_mem mem]
    exact le_trans (sub_le_self _ (Truncation.nonneg _ _ _)) (close U n x hz u)
  have far : ε ≤ ‖x‖ := le_of_not_gt fun hx => mem (b (mem_ball_zero_iff.mpr hx))
  rw [weighted,indicator_of_notMem mem,exact_outside _ _ (le_trans (le_of_lt small) far)]
  exact le_trans (sub_nonpos.mpr (lower U n x)) (by norm_num)

end SliceOscillations.Orbit.Stable
