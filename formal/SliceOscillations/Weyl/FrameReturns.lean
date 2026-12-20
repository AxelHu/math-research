import SliceOscillations.Weyl.Frames

/-! Every finite frame admits arbitrarily accurate mean returns. This
does not require the initial record itself to belong to the limiting hull. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Weyl.FrameReturns

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Paths Tracks Frames

theorem all {x : Torus} {y : ℝ} (h : Paths.Main.Good x y) (d : ℕ) {ε : ℝ} (a : 0 < ε) :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ n in atTop, ∀ p ∈ Windows.orbit (Optimal.start x y),
      (∑ i ∈ Finset.range n, distAt d k p i) ≤ n * ε := by
  let η := ε^2 / (d+1:ℝ)
  obtain ⟨k,t,q,w⟩ := Recurrence.choose h (show 0 < η by unfold η; positivity) (half_pos a)
  refine ⟨k,t,?_⟩
  filter_upwards [w] with n u p m
  have e (j : Fin d) :
      (∑ i ∈ Finset.range n, (p.2 (i+k+j)-p.2 (i+j))^2) ≤ n * η := by
    have b := u (move j p) (Windows.move_mem _ _ m)
    simpa only [move,Nat.add_comm (j:ℕ)] using b
  have b : (∑ i ∈ Finset.range n, energy d k p i) ≤ n * ε^2 := by
    unfold energy
    rw [Finset.sum_comm]
    apply (Finset.sum_le_sum (fun j _ => e j)).trans
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [show η = ε^2 / (d+1:ℝ) from rfl,← mul_div_assoc,div_le_iff₀ (by positivity : 0 < (d+1:ℝ))]
    nlinarith
  have v := Finset.sum_le_sum (s := Finset.range n) (fun i _ => Frames.bound d p i a q)
  rw [← Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul] at v
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 2*ε)
  linarith

end SliceOscillations.Weyl.FrameReturns
