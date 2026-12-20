import MobiusOverlaps.UpperRates
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Real

/-! Occupied grid laws for Borel probability measures. The grid
uses the ambient four coordinates and the half-open convention.
The support hypothesis is only almost-everywhere membership. -/

noncomputable section
open Set MeasureTheory
open scoped Classical
namespace MobiusOverlaps.Example

def tile (k : ℕ) (i : Cell) := {z : Space | grid k z = i}

theorem tile_measurable (k : ℕ) (i : Cell) : MeasurableSet (tile k i) := by
  have h : Measurable (grid k) := by
    refine measurable_pi_lambda _ fun j => ?_
    exact Int.measurable_floor.comp (measurable_const.mul
      (show Continuous (fun z : Space => z j) by fun_prop).measurable)
  exact h (measurableSet_singleton i)

theorem tiles_disjoint (k : ℕ) : PairwiseDisjoint (↑(candidates k) : Set Cell) (tile k) := by
  intro a _ b _ hab
  exact Set.disjoint_left.mpr fun _ ha hb => hab (Eq.trans (Eq.symm ha) hb)

theorem tiles_cover (k : ℕ) : compactSet ⊆ ⋃ i ∈ candidates k, tile k i := by
  intro z hz
  exact mem_iUnion₂.mpr ⟨grid k z,candidates_cover k ⟨_,hz,rfl⟩,rfl⟩

variable (μ : Measure Space) [IsProbabilityMeasure μ]

def tileMass (k : ℕ) (i : Cell) := μ.real (tile k i)

theorem tile_sum (hμ : ∀ᵐ z ∂μ, z ∈ compactSet) (k : ℕ) :
    ∑ i ∈ candidates k, tileMass μ k i = 1 := by
  let U := ⋃ i ∈ candidates k, tile k i
  have meas : MeasurableSet U :=
    (candidates k).measurableSet_biUnion fun i _ => tile_measurable k i
  have z : μ Uᶜ = 0 := measure_mono_null (compl_subset_compl.mpr (tiles_cover k)) hμ
  have hz : μ.real Uᶜ = 0 := by simp [Measure.real,z]
  rw [probReal_compl_eq_one_sub meas,sub_eq_zero] at hz
  exact (measureReal_biUnion_finset (μ := μ) (tiles_disjoint k)
    (fun i _ => tile_measurable k i)).symm.trans hz.symm

def charged (k : ℕ) := (candidates k).filter fun i => 0 < tileMass μ k i

theorem charged_sum (hμ : ∀ᵐ z ∂μ, z ∈ compactSet) (k : ℕ) :
    ∑ i ∈ charged μ k, tileMass μ k i = 1 := by
  refine Eq.trans ?_ (tile_sum μ hμ k)
  refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi h => ?_
  exact le_antisymm (not_lt.mp fun hp => h (Finset.mem_filter.mpr ⟨hi,hp⟩)) measureReal_nonneg

omit [IsProbabilityMeasure μ] in
theorem charged_occupied (hμ : ∀ᵐ z ∂μ, z ∈ compactSet) (k : ℕ) :
    ↑(charged μ k) ⊆ grid k '' compactSet := by
  intro i hi
  have a := (Finset.mem_filter.mp hi).2
  by_contra h
  have sub : tile k i ⊆ compactSetᶜ := by
    intro z hz h'
    exact h ⟨z,h',hz⟩
  have hz : μ (tile k i) = 0 := measure_mono_null sub hμ
  simp [tileMass,Measure.real,hz] at a

def fromMeasure (hμ : ∀ᵐ z ∂μ, z ∈ compactSet) (k : ℕ) : CellLaw k where
  support := charged μ k
  p := tileMass μ k
  ne := by
    by_contra h
    have e := charged_sum μ hμ k
    rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty] at e
    exact zero_ne_one e
  pos _ hi := (Finset.mem_filter.mp hi).2
  total := charged_sum μ hμ k
  occupied := charged_occupied μ hμ k

end MobiusOverlaps.Example
