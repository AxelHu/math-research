import MobiusOverlaps.Blocks
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.MeasureTheory.Constructions.Cylinders

/-! Approximation by events depending on finitely many coordinates
of a two-sided process. The alphabet can be any measurable space. -/

noncomputable section
open MeasureTheory Set
open scoped symmDiff ENNReal
namespace MobiusOverlaps.Cuts

variable {A : Type*}

def Window (m : ℤ) (S : Set (Path A)) :=
  ∀ x y : Path A, (∀ j, -m ≤ j → j ≤ m → x j = y j) → (x ∈ S ↔ y ∈ S)

variable [MeasurableSpace A]

theorem cylinder_ring (A : Type*) [MeasurableSpace A] :
    IsSetRing (measurableCylinders (fun _ : ℤ => A)) :=
  ⟨empty_mem_measurableCylinders _,fun _ _ => union_mem_measurableCylinders,
    fun _ _ => diff_mem_measurableCylinders⟩

theorem cylinder_window {S : Set (Path A)}
    (hS : S ∈ measurableCylinders (fun _ : ℤ => A)) :
    MeasurableSet S ∧ ∃ m : ℤ, Window m S := by
  obtain ⟨t,U,hU,rfl⟩ := (mem_measurableCylinders _).mp hS
  constructor
  · exact (show Measurable (fun x : Path A => t.restrict x) from
      measurable_pi_lambda _ (fun i => measurable_pi_apply i.val)) hU
  obtain ⟨m,hm⟩ := Finite.bddAbove_range (fun i : t => |i.val|)
  refine ⟨m,fun x y h => ?_⟩
  have e : t.restrict x = t.restrict y := by
    funext i
    have b : |i.val| ≤ m := hm (mem_range_self i)
    exact h i.val (abs_le.mp b).1 (abs_le.mp b).2
  rw [mem_cylinder,mem_cylinder,e]

namespace Process

variable (p : Process A)

theorem window_approximation {S : Set (Path A)} (hS : MeasurableSet S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Set (Path A), MeasurableSet T ∧ (∃ m, Window m T) ∧ p.law.real (T ∆ S) < ε := by
  have cover : ∃ D : Set (Set (Path A)), D.Countable ∧
      D ⊆ measurableCylinders (fun _ : ℤ => A) ∧ p.law (⋃₀ D)ᶜ = 0 := by
    refine ⟨{univ},countable_singleton _,singleton_subset_iff.mpr
      (univ_mem_measurableCylinders _),?_⟩
    simp
  obtain ⟨T,hT,small⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    (cylinder_ring A) cover generateFrom_measurableCylinders.symm hS
      (ENNReal.ofReal_pos.mpr hε)
  have h := cylinder_window hT
  exact ⟨T,h.1,h.2,ENNReal.toReal_lt_of_lt_ofReal small⟩

theorem shift_measure {S : Set (Path A)} (hS : MeasurableSet S) (b : ℤ) :
    p.law.real (shift b ⁻¹' S) = p.law.real S := by
  rw [measureReal_def,←Measure.map_apply (measurable_shift _) hS,p.stationary,measureReal_def]

end Process
end MobiusOverlaps.Cuts
