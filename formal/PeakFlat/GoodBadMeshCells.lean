import PeakFlat.ActualRieszCells
import PeakFlat.SubunitPhaseGroups

/-! The good cells meet the positive phase-test superlevel set.
Every remaining occupied cell lies entirely in the genuine bad
tail and their total mass is therefore exponentially small. -/
noncomputable section
namespace PeakFlat.GoodBadMeshCells
open MeasureTheory Measure Set Finset Real Module
open PeakFlat.PhaseTestTail PeakFlat.ActualRieszCells PeakFlat.MeshMaxMass
  PeakFlat.EuclideanGrid PeakFlat.SubunitPhaseGroups
open scoped ENNReal NNReal
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

noncomputable def goodCells (ν : Measure V) (R r : ℝ) {n : ℕ}
    (Y : Fin n→V→ℝ) (b : ℝ) : Finset (Addr V) := by
  classical
  exact (occupied ν R r).filter (fun z=>∃ x∈mesh r z,(n:ℝ)*b/4≤∑ j,Y j x)

noncomputable def badCells (ν : Measure V) (R r : ℝ) {n : ℕ}
    (Y : Fin n→V→ℝ) (b : ℝ) : Finset (Addr V) := by
  classical
  exact (occupied ν R r) \ goodCells ν R r Y b

theorem bad_cell_mass_le_true_tail (ν : Measure V) [IsProbabilityMeasure ν]
    {R r : ℝ} (hr : 0<r) {n : ℕ} (Y : Fin n→V→ℝ) (b : ℝ) :
    (∑ z∈badCells ν R r Y b,ν.real (mesh r z))≤ν.real {x | (∑ j,Y j x)<(n:ℝ)*b/4} := by
  classical
  let B := badCells ν R r Y b
  have hSub : (⋃ z∈B,mesh r z)⊆{x | (∑ j,Y j x)<(n:ℝ)*b/4} := by
    intro x hx
    obtain ⟨z,hz,hx⟩ := mem_iUnion₂.mp hx
    obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hz
    change (∑ j : Fin n,Y j x)<(n:ℝ)*b/4
    by_contra! H
    exact h₂ (Finset.mem_filter.mpr ⟨h₁,x,hx,H⟩)
  have hD : (B:Set (Addr V)).PairwiseDisjoint (mesh r) :=
    fun z _ y _ hne=>mesh_disjoint hr (mem_univ _) (mem_univ _) hne
  have H := measureReal_mono hSub (measure_ne_top ν _)
  rw [measureReal_def,measure_biUnion_finset hD (fun z _=>mesh_measurable r z),
    ENNReal.toReal_sum (fun _ _=>measure_ne_top ν _)] at H
  exact H

theorem good_bad_cells_uniform_phase_bounds (ν : Measure V) [IsProbabilityMeasure ν]
    {R : ℝ} (hR : 0≤R) (hB : ∀ᵐ x ∂ν,‖x‖≤R) :
    ∃ c>0,∃ D : ℝ,∀ {n : ℕ} (ξ : ℕ→V) (w : Fin n→ℂ),
      (∀ j,‖w j‖=1) → (∀ j,4*‖ξ j‖≤‖ξ (j+1)‖) → 4≤‖ξ 0‖ →
      ∀ {r b : ℝ}, 0<r → r≤1 → 0≤b → b≤1 → (∀ j<n,‖ξ j‖≤r⁻¹) →
      let Y := phaseMode ξ w
      (∫ x,phaseTest Y (-b/8) x ∂ν)≤(1-b^2/16)^n →
      ((goodCells ν R r Y b).card:ℝ)*(c*r^finrank ℝ V)≤Real.exp (2*D-(n:ℝ)*b^2/64) ∧
      (∑ z∈badCells ν R r Y b,ν.real (mesh r z))≤Real.exp (-(n:ℝ)*b^2/64) := by
  classical
  obtain ⟨c,hc,D,H⟩ := actual_occupied_phase_test ν hR hB
  refine ⟨c,hc,D,?_⟩
  intro n ξ w hw hL hFirst r b hr hr₁ hb hb₁ hCut Y hMoment
  have hα : 0≤b/8 := by positivity
  have hα₁ : b/8≤1/2 := by linarith only [hb₁]
  have hG := (H ξ w (b/8) hw hα hα₁ hL hFirst hr hr₁ hCut).2
    ((n:ℝ)*b^2/64) (goodCells ν R r Y b)
    (fun _ hz=>(Finset.mem_filter.mp hz).1)
    (fun z hz=>by
      obtain ⟨x,hx,hY⟩ := (Finset.mem_filter.mp hz).2
      exact ⟨x,hx,test_large_on_good Y (phaseMode_abs ξ w hw) hb hb₁ x hY⟩)
  have hBad := (bad_cell_mass_le_true_tail ν (R:=R) hr Y b).trans
    (true_phase_bad_mass ν Y (phaseMode_abs ξ w hw) (phaseMode_measurable ξ w) hb hb₁ hMoment)
  exact ⟨hG,hBad⟩

#print axioms good_bad_cells_uniform_phase_bounds
end PeakFlat.GoodBadMeshCells
