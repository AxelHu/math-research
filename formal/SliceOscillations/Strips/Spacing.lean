import SliceOscillations.Strips.Scales

/-! At the cylinder scale even a closed ball meets at most one address cell. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Strips.Spacing

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

theorem same (i : Letter) (x y : ℂ) :
    dist (tiny.step i x) (tiny.step i y) = (125:ℝ)⁻¹ * dist x y := by
  have a := tiny.word_sim 1 (fun _ => i) x y
  rw [pow_one] at a
  exact a

theorem apart {n : ℕ} {w u : Word n} (ne : w ≠ u) {x y : ℂ}
    (mx : x ∈ cell w) (my : y ∈ cell u) : 2*r n < dist x y := by
  induction n generalizing x y with
  | zero => exact (ne (Subsingleton.elim _ _)).elim
  | succ n ih =>
    obtain ⟨x,a,rfl⟩ := mx
    obtain ⟨y,b,rfl⟩ := my
    let w' : Word n := fun i => w i.succ
    let u' : Word n := fun i => u i.succ
    have h : tiny.wordMap n w' x ∈ cell w' := ⟨_,a,rfl⟩
    have g : tiny.wordMap n u' y ∈ cell u' := ⟨_,b,rfl⟩
    change 2*r (n+1) <
      dist (tiny.step (w 0) (tiny.wordMap n w' x)) (tiny.step (u 0) (tiny.wordMap n u' y))
    by_cases t : w 0 = u 0
    · have d : w' ≠ u' := by
        intro e
        exact ne (funext fun i => Fin.cases t (fun j => congrFun e j) i)
      rw [t,same]
      linarith [ih d h g,Scales.step n]
    have z := tiny.first_gap tiny_spaced t (GPBranchCount.inside w' h) (GPBranchCount.inside u' g)
    have bound : r n ≤ 25 := by
      rw [r,radius]
      exact mul_le_of_le_one_right (by norm_num) (inv_le_one_of_one_le₀ (scale_one n))
    exact lt_of_lt_of_le (by linarith [Scales.step n]) z

theorem single (v : Circle) (y : ℝ) (z : ℂ) {n : ℕ} {R : ℝ} (m : n = 0 ∨ R ≤ r n) :
    count v y (closedBall z R) n ≤ 1 := by
  rcases m with rfl|m
  · exact (GPBranchCount.count_le _ _ _ _).trans (Growth.zero _ _)
  refine Finset.card_le_one.mpr fun w a u b => ?_
  obtain ⟨x,⟨_,h⟩,p⟩ := mem_hit.mp a
  obtain ⟨y,⟨_,g⟩,q⟩ := mem_hit.mp b
  by_contra e
  have t := dist_triangle_right x y z
  linarith [apart e p q,mem_closedBall.mp h,mem_closedBall.mp g]

end SliceOscillations.Strips.Spacing
