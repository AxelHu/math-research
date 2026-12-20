import SliceOscillations.Distribution.Balance

/-! Compactness upgrades every nonempty open target to bounded
gaps between visiting lags. For the covariance sequence this gives
uniform almost periods and recurring intervals of either sign. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Distribution.Syndetic

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Correlation

def BoundedGaps (P : ℕ → Prop) : Prop :=
  ∃ M : ℕ, ∀ k : ℕ, ∃ n, k ≤ n ∧ n ≤ k+M ∧ P n

theorem reaches (x : Torus) {U : Set Torus} (op : IsOpen U) (ne : U.Nonempty) :
    ∃ j : ℕ, x + j • Rotation.shift ∈ U := by
  obtain ⟨a,ha⟩ := ne
  have d := (mul_left_surjective (e x)).denseRange.comp
    (tiny.rotation_dense tiny_residue) (continuous_const.mul continuous_id)
  obtain ⟨_,⟨j,rfl⟩,h⟩ := Dense.exists_mem_open d (op.preimage e.symm.continuous)
    ⟨e a,by rwa [mem_preimage,e.symm_apply_apply]⟩
  change e.symm (e x * spin j) ∈ U at h
  rw [← Rotation.step,e.symm_apply_apply] at h
  exact ⟨j,h⟩

theorem visits {U : Set Torus} (op : IsOpen U) (ne : U.Nonempty) :
    BoundedGaps (fun n => n • Rotation.shift ∈ U) := by
  let A := fun j : ℕ => (fun x : Torus => x + j • Rotation.shift) ⁻¹' U
  have opened (j : ℕ) : IsOpen (A j) := op.preimage (continuous_id.add continuous_const)
  have cover : (univ : Set Torus) ⊆ ⋃ j, A j :=
    fun x _ => mem_iUnion.mpr (reaches x op ne)
  obtain ⟨s,h⟩ := isCompact_univ.elim_finite_subcover A opened cover
  refine ⟨s.sup id,fun k => ?_⟩
  obtain ⟨j,m,w⟩ := mem_iUnion₂.mp (h (mem_univ (k • Rotation.shift)))
  refine ⟨k+j,Nat.le_add_right _ _,Nat.add_le_add_left (Finset.le_sup (f := id) m) k,?_⟩
  change (k+j) • Rotation.shift ∈ U
  rw [add_smul]
  exact w

def lag (n : ℕ) := cov (n • Rotation.shift)

theorem almost_periods {ε : ℝ} (p : 0 < ε) :
    BoundedGaps (fun n => ∀ j, |lag (j+n) - lag j| < ε) := by
  have c := CompactSpace.uniformContinuous_of_continuous Correlation.continuous
  obtain ⟨δ,q,u⟩ := Metric.uniformContinuous_iff.mp c ε p
  obtain ⟨M,h⟩ := visits (U := ball (0 : Torus) δ) isOpen_ball ⟨_,mem_ball_self q⟩
  refine ⟨M,fun k => ?_⟩
  obtain ⟨n,a,b,g⟩ := h k
  refine ⟨n,a,b,fun j => ?_⟩
  rw [lag,lag,← Real.dist_eq,add_smul]
  apply u
  simpa only [add_zero] using
    (show dist (j • Rotation.shift + n • Rotation.shift) (j • Rotation.shift + 0) < δ by
      rw [dist_add_left]
      exact g)

theorem peaks {b : ℝ} (h : b < cov 0) : BoundedGaps (fun n => b < lag n) :=
  visits (U := {z | b < cov z}) (isOpen_lt continuous_const Correlation.continuous) ⟨0,h⟩

theorem dips : ∃ b : ℝ, b < 0 ∧ BoundedGaps (fun n => lag n < b) := by
  obtain ⟨z,h⟩ := Balance.negative
  obtain ⟨b,p,q⟩ := exists_between h
  exact ⟨b,q,visits (U := {x | cov x < b})
    (isOpen_lt Correlation.continuous continuous_const) ⟨z,p⟩⟩

end SliceOscillations.Distribution.Syndetic
