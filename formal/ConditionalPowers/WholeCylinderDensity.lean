import ConditionalPowers.CylinderGain
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace ConditionalPowers.WholeCylinderDensity
open OrdinaryStop TransferStops FirstGoodCylinders CylinderGain PhysicalBandDensity
variable {I : Type*} [Fintype I] [DecidableEq I] {A : I→Type*}
  [∀ i,Fintype (A i)] [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

def asRect (w : Sync A) : Rect A := fun i => List.ofFn (w.2 i)

omit [Fintype I] [DecidableEq I] [∀ i,Fintype (A i)] [∀ i,MeasurableSpace (A i)]
  [∀ i,MeasurableSingletonClass (A i)] in
theorem sync_rect (w : Sync A) : rectangle (asRect w) = fibre w := by
  ext x
  change (∀ i (j : Fin _), x i j = (List.ofFn (w.2 i)).get j) ↔ label w.1 x = w.2
  simp only [List.get_eq_getElem,List.getElem_ofFn]
  constructor
  · intro h
    funext i j
    exact h i ⟨j,by simpa only [List.length_ofFn] using j.isLt⟩
  · intro h i j
    exact congrFun (congrFun h i) ⟨j,by simpa only [List.length_ofFn] using j.isLt⟩

/-- The regular-density portion of Lemma 5.1. The exact measure equality
is the countable sum of whole, non-overlapping coding cylinder restrictions;
no restriction of such a cylinder to an ad hoc 'good' subset is used. -/
theorem piecewise (μ : Measure (Addr A)) [IsFiniteMeasure μ] (F : Addr A→V) (hF : Measurable F)
    (d : ∀ i,A i→ℝ) (pad : ∀ i,A i) (D : ℝ) (hD : 0<D) (hd : ∀ i e,d i e≤D)
    (φ : SchwartzMap V ℝ) (hone : ∫ x,φ x=1) (Ω : Set (Addr A)) (P : Set (Rect A))
    (hin : ∀ v ∈ P, rectangle v ⊆ Ω)
    (hfull : ∀ᵐ x ∂μ.restrict Ω, x∈⋃ v ∈ P, rectangle v)
    (hg : ∀ v ∈ P, ∃ δ, HasGain (μ.restrict (rectangle v)) F d pad φ δ) :
    (μ.restrict Ω).map F = Measure.sum (fun w : {w : Sync A // First P w} =>
      (μ.restrict (fibre w.val)).map F) ∧
      ∀ w : {w : Sync A // First P w}, Regular ((μ.restrict (fibre w.val)).map F) := by
  classical
  let S := ⋃ v ∈ P, rectangle v
  have hS : S ⊆ Ω := by
    intro x hx
    obtain ⟨v,hv,hxv⟩ := Set.mem_iUnion₂.mp hx
    exact hin v hv hxv
  have hEq : μ.restrict Ω = μ.restrict S :=
    (Measure.restrict_eq_self_of_ae_mem hfull).symm.trans (Measure.restrict_restrict_of_subset hS)
  constructor
  · rw [hEq,show μ.restrict S = _ from restrict_sum μ P,Measure.map_sum hF.aemeasurable]
  · intro w
    obtain ⟨v,hv,hsub⟩ := w.property.1
    obtain ⟨δ,hvG⟩ := hg v hv
    have H := descendant (μ.restrict (rectangle v)) F hF d pad D hD hd φ hone δ hvG (asRect w.val)
    rw [sync_rect,Measure.restrict_restrict_of_subset hsub] at H
    exact H

/-- Empty-prefix variant: the entire observed law is one regular L^(1+ε)
summand, not merely a countable mixture. -/
theorem whole (μ : Measure (Addr A)) [IsFiniteMeasure μ] (F : Addr A→V) (hF : Measurable F)
    (d : ∀ i,A i→ℝ) (pad : ∀ i,A i) (D : ℝ) (hD : 0<D) (hd : ∀ i e,d i e≤D)
    (φ : SchwartzMap V ℝ) (hone : ∫ x,φ x=1) (δ : ℝ) (hg : HasGain μ F d pad φ δ) :
    Regular (μ.map F) := by
  let v : Rect A := fun _ => []
  have he : rectangle v = univ := by
    ext x
    simp [rectangle,v]
  simpa only [he,Measure.restrict_univ] using descendant μ F hF d pad D hD hd φ hone δ hg v

#print axioms piecewise
#print axioms whole
end ConditionalPowers.WholeCylinderDensity
