import SliceOscillations.Orbit.InfiniteMean

/-! Finite angular nets make the time average of each continuous test
uniform over every starting phase. A large lower average then holds in every block. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Orbit.UniformOrbit

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Distribution Averages.Maximal

def block (f : Torus → ℝ) (x : Torus) :=
  avg (fun n : ℕ => f (x+n • Rotation.shift))

theorem mono {f g : Torus → ℝ} (b : ∀ x, f x ≤ g x) (x : Torus) (n : ℕ) :
    block f x n ≤ block g x n :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun _ _ => b _)) (by positivity)

theorem uniform {f : Torus → ℝ} (c : Continuous f) {K : ℝ}
    (h : K < ErgodicMean.mean volume f) :
    ∀ᶠ n in atTop, ∀ x, K < block f x n := by
  obtain ⟨b,p,q⟩ := exists_between h
  obtain ⟨δ,u,d⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous c) (b-K) (sub_pos.mpr p)
  let A := fun x : Torus => ball x δ
  have cover : (univ : Set Torus) ⊆ ⋃ x, A x :=
    fun x _ => mem_iUnion.mpr ⟨x,mem_ball_self u⟩
  obtain ⟨s,net⟩ := isCompact_univ.elim_finite_subcover A (fun _ => isOpen_ball) cover
  have many : ∀ᶠ n in atTop, ∀ z ∈ s, b < block f z n :=
    (eventually_all_finset s).mpr fun z _ => (LagLaw.sample c z).eventually (lt_mem_nhds q)
  filter_upwards [many,eventually_gt_atTop 0] with n t a x
  obtain ⟨z,m,w⟩ := mem_iUnion₂.mp (net (mem_univ x))
  have e (j : ℕ) : |f (x+j • Rotation.shift) - f (z+j • Rotation.shift)| ≤ b-K := by
    rw [← Real.dist_eq]
    apply le_of_lt
    apply d
    rw [dist_add_right]
    exact w
  have r : |block f x n - block f z n| ≤ b-K := AverageBound.uniform e a
  linarith [(abs_le.mp r).1,t z m]

theorem all {F : Torus → ℝ} (h : ∀ K : ℝ, ∃ f : Torus → ℝ, Continuous f ∧
    (∀ x, f x ≤ F x) ∧ K < ErgodicMean.mean volume f) (K : ℝ) :
    ∀ᶠ n in atTop, ∀ x, K < block F x n := by
  obtain ⟨f,c,b,p⟩ := h K
  filter_upwards [uniform c p] with n u x
  exact (u x).trans_le (mono b x n)

end SliceOscillations.Orbit.UniformOrbit
