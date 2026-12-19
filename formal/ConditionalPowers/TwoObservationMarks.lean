import ConditionalPowers.PhysicalJointRows
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic
noncomputable section
open Set Real MeasureTheory
open scoped Classical
namespace ConditionalPowers.TwoObservationMarks
open PhysicalJointRows
variable {X U C F:Type*} [MeasurableSpace X] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
/-- Mark after fixing the parent but before the cell, the direction,
or its slab center. In the joint row a single actual terminal translation
must meet both tests, which is stronger than separate marginal bounds. -/
theorem node {k:ℕ} (μ:Measure X) [IsFiniteMeasure μ] (H:Set X) (W:X→U) (T:X→F)
    (P:F→L[ℝ]E k) (cell:X→C) (idx:C→Fin k→ℤ) (a m M:ℝ) (ha:0<a) (hm:0<m) (hM:a*m≤M)
    (hi:∀ x,StoppedFloorCells.tag (M • P (T x))=idx (cell x))
    (mb mj:U→Bool) (eb ej cb cj:ℝ)
    (hmb:μ.real (H∩{x|mb (W x)=true})≤eb*μ.real H)
    (hmj:μ.real (H∩{x|mj (W x)=true})≤ej*μ.real H)
    (hb:∀ y:Fin k→ℝ,μ.real (H∩{x|mb (W x)=false ∧ ∃ z∈H,W z=W x ∧
        ‖EuclideanTailCap.supMap k (P (T z))-y‖≤1/(a*m)})≤cb*μ.real H)
    (hj:∀ (v:F),‖v‖=1 → P v=0 → ∀ y:Option (Fin k)→ℝ,μ.real (H∩{x|mj (W x)=false ∧
        ∃ z∈H,W z=W x ∧ ‖join ((EuclideanTailCap.supMap k).comp P) (innerSL ℝ v) (T z)-y‖≤1/(a*m)})≤cj*μ.real H) :
    let mark:=fun j=>mb j || mj j
    μ.real (H∩{x|mark (W x)=true})≤(eb+ej)*μ.real H ∧
    (∀ c,μ.real (H∩{x|mark (W x)=false ∧ ∃ z∈H,W z=W x ∧ cell z=c})≤cb*μ.real H) ∧
    ∀ c (v:F),‖v‖=1 → P v=0 → ∀ t,μ.real (H∩{x|mark (W x)=false ∧ ∃ z∈H,W z=W x ∧ cell z=c ∧
       |a*innerSL ℝ v (T z)-t|≤m⁻¹})≤cj*μ.real H := by
  intro mark
  refine ⟨?_,?_,?_⟩
  · have hs:H∩{x|mark (W x)=true}⊆(H∩{x|mb (W x)=true})∪(H∩{x|mj (W x)=true}) := by
      rintro x ⟨hx,hx'⟩
      rcases Bool.or_eq_true_iff.mp hx' with h|h
      · exact Or.inl ⟨hx,h⟩
      · exact Or.inr ⟨hx,h⟩
    exact (measureReal_mono (μ:=μ) hs).trans ((measureReal_union_le _ _).trans ((add_le_add hmb hmj).trans_eq (add_mul ..).symm))
  · intro c
    refine (measureReal_mono (μ:=μ) ?_).trans (hb (fun j=>(idx c j:ℝ)/M))
    rintro x ⟨hx,hh,z,hz,he,hc⟩
    exact ⟨hx,(Bool.or_eq_false_iff.mp hh).1,z,hz,he,PhysicalJointRows.cell P (T z) (idx c) a m M ha hm hM ((hi z).trans (congrArg idx hc))⟩
  · intro c v hv hv₀ t
    refine (measureReal_mono (μ:=μ) ?_).trans (hj v hv hv₀ (put (fun j=>(idx c j:ℝ)/M) (t/a)))
    rintro x ⟨hx,hh,z,hz,he,hc,hsl⟩
    exact ⟨hx,(Bool.or_eq_false_iff.mp hh).2,z,hz,he,cell_and_slab P (innerSL ℝ v) (T z) (idx c) a m M t ha hm hM ((hi z).trans (congrArg idx hc)) hsl⟩
#print axioms node
end ConditionalPowers.TwoObservationMarks
