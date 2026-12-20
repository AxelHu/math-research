import SliceOscillations.Scalars.Mixing

/-! The means decrease. A lift loses exactly their difference in L¹.
Combining this with prefix mixing forces convergence to one common scalar. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Scalars.Flatten

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Prefix Tests Distance Densities Residual Mixing

variable {p : Paths.Tracks.Space} {η : ℕ → Measure ℝ}

theorem range (p : Paths.Tracks.Space) (η : ℕ → Measure ℝ) (i : ℕ) :
    score p η i ∈ Icc 0 1 := by
  refine ⟨integral_nonneg fun y => (Densities.bounds _ y).1,?_⟩
  have a := integral_mono (Densities.finite (η i) (sigma (direction p.1 i))) (integrable_const (1:ℝ))
    (show value (η i) ≤ fun _ => 1 from fun y => (Densities.bounds _ y).2)
  simpa only [integral_const,probReal_univ,one_smul] using a

theorem decreasing (h : Lift p η) (t : typical p.1) : Antitone (score p η) := by
  intro i j e
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le e
  exact sub_nonneg.mp ((Distance.nonneg _ _ _).trans_eq (defect h t i k))

theorem collapse (h : Lift p η) (t : typical p.1) :
    ∃ c ∈ Icc (0:ℝ) 1,
      Tendsto (fun n => d (direction p.1 n) (value (η n)) (flat c)) atTop (𝓝 0) := by
  have b : BddBelow (Set.range (score p η)) := by
    refine ⟨0,?_⟩
    rintro _ ⟨i,rfl⟩
    exact (range p η i).1
  let c := ⨅ i, score p η i
  have l (i : ℕ) : c ≤ score p η i := ciInf_le b _
  refine ⟨c,⟨le_ciInf fun i => (range p η i).1,(l 0).trans (range p η 0).2⟩,?_⟩
  refine Metric.tendsto_nhds.mpr fun ε a => ?_
  have m : Tendsto (score p η) atTop (𝓝 c) := tendsto_atTop_ciInf (decreasing h t) b
  obtain ⟨i,u⟩ := (m.eventually (gt_mem_nhds (show c < c+ε/4 by linarith))).exists
  have j := Mixing.all (residual (η i)) (direction p.1 i)
  obtain ⟨K,w⟩ := eventually_atTop.mp
    (j.eventually (gt_mem_nhds (show 0 < ε/4 by positivity)))
  refine eventually_atTop.mpr ⟨i+K,fun n hn => ?_⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_right i K).trans hn)
  let v := direction p.1 (i+k)
  let g := avg (direction p.1 i) k (value (η i))
  have q : d v g (flat (score p η i)) < ε/4 := by
    unfold v
    rw [Residual.shift]
    exact w k (by omega)
  have test : Test g := Tests.average (residual _) _ _
  have r := triangle v (residual (η (i+k))) test (constant c)
  have r' := triangle v test (constant (score p η i)) (constant c)
  rw [constants,abs_of_nonneg (sub_nonneg.mpr (l i))] at r'
  have d' : d v (value (η (i+k))) g = score p η i - score p η (i+k) := defect h t _ _
  rw [d'] at r
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (Distance.nonneg _ _ _)]
  change d v (value (η (i+k))) (flat c) < ε
  linarith only [r,r',q,u,l (i+k),a]

end SliceOscillations.Scalars.Flatten
