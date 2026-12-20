import SliceOscillations.Orbit.MovingPairs
import SliceOscillations.Orbit.Stable

/-! The lower bound is stable under moving observation starts and
lag blocks. The two block lengths tend to infinity independently on linear scales. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Orbit.BlockEstimate

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Distribution Spectrum UniformOrbit MovingPairs Averages.Maximal Stable

def statistic (a : ℕ → ℝ) (V : Set Torus) (n s r : ℕ) :=
  avg (fun j : ℕ => weighted V ((r+j) • Rotation.shift) (energy a s (r+j) n))

theorem finite {f g : ℕ → ℝ} {m : ℕ} (p : 0 < m)
    (h : ∀ j < m, f j ≤ g j + 1) :
    avg f m ≤ avg g m + 1 := by
  have u := Finset.sum_le_sum (s := Finset.range m) (fun j t => h j (Finset.mem_range.mp t))
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at u
  have v := mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ (m:ℝ)⁻¹)
  rw [mul_add,inv_mul_cancel₀ (by positivity : (m:ℝ) ≠ 0)] at v
  exact v

theorem nonneg (a : ℕ → ℝ) (s k n : ℕ) : 0 ≤ energy a s k n := by
  unfold energy avg Pairs.squaredGap
  positivity

theorem divergence {a : ℕ → ℝ} {v : Circle} (law : WindowLaw.Law v a)
    (h : GrowingWindows.Law v a) {V : Set Torus} (u : V ∈ 𝓝 (0:Torus))
    (A : ℕ) (K : ℝ) :
    ∃ N M : ℕ, ∀ n ≥ N, ∀ m ≥ M, ∀ s r : ℕ, s+r+m ≤ A*n →
      K < statistic a V n s r m := by
  have t := PerfectSupport.local_divergence PerfectSupport.zero (univ_mem : univ ∈ 𝓝 (0:Torus))
  obtain ⟨g,c,q,δ,p,b⟩ := Stable.minorant t u (K+1)
  obtain ⟨N,y⟩ := eventually_atTop.1 (MovingPairs.increments law h A p)
  obtain ⟨M,z⟩ := eventually_atTop.1
    ((UniformOrbit.uniform c q).and (eventually_gt_atTop 0))
  refine ⟨N,M,fun n hn m hm s r bounds => ?_⟩
  have e : block g (r • Rotation.shift) m ≤ statistic a V n s r m + 1 := by
    apply finite (z m hm).2
    intro j hj
    have gap := (abs_lt.mp (y n hn s (r+j) (by omega))).1
    rw [← add_smul]
    exact b _ _ (nonneg _ _ _ _) (by linarith)
  exact lt_of_add_lt_add_right (((z m hm).1 (r • Rotation.shift)).trans_le e)

theorem initial {a : ℕ → ℝ} {v : Circle} (law : WindowLaw.Law v a)
    (h : GrowingWindows.Law v a) {V : Set Torus} (u : V ∈ 𝓝 (0:Torus)) :
    Tendsto (fun n => statistic a V n 0 0 n) atTop atTop := by
  apply Filter.tendsto_atTop.mpr
  intro K
  obtain ⟨N,M,y⟩ := divergence law h u 1 K
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop M] with n a' b
  exact (y n a' n b 0 0 (by omega)).le

end SliceOscillations.Orbit.BlockEstimate
