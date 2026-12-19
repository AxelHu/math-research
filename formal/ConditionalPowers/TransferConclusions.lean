import ConditionalPowers.QuantifiedCylinders
import ConditionalPowers.CompactCodedWords
import ConditionalPowers.LocalObservationUpper
import Mathlib.Tactic
noncomputable section
open MeasureTheory ProbabilityTheory Metric Set Filter Topology
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory
namespace ConditionalPowers.TransferConclusions
open OrdinaryStop TransferStops FirstGoodCylinders CylinderGain QuantifiedCylinders PhysicalBandDensity FibreMeasure

variable {I : Type*} [Fintype I] [DecidableEq I] {A : I→Type*}
  [∀ i,Nonempty (A i)] [∀ i,Fintype (A i)] [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)]
  {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [HasBesicovitchCovering X]

omit [∀ i,Nonempty (A i)] in
theorem regular {k : ℕ} (μ : Measure (Addr A)) [IsFiniteMeasure μ] (Ω : Set (Addr A))
    (F : Addr A→EuclideanSpace ℝ (Fin k)) (hF : Measurable F) (d : ∀ i,A i→ℝ) (pad : ∀ i,A i)
    (D : ℝ) (hD : 0<D) (hd : ∀ i e,d i e≤D) (φ : SchwartzMap (EuclideanSpace ℝ (Fin k)) ℝ)
    (hone : ∫ x,φ x=1) (hc : Covers μ Ω F d pad φ) :
    ∃ P : Set (Rect A), (μ.restrict Ω).map F = Measure.sum
      (fun w : {w:Sync A // First P w} => (μ.restrict (fibre w.val)).map F) ∧
      ∀ w : {w:Sync A // First P w}, Regular ((μ.restrict (fibre w.val)).map F) := by
  obtain ⟨P,hin,hfull,hg⟩ := hc 1 (by decide)
  exact ⟨P,WholeCylinderDensity.piecewise μ F hF d pad D hD hd φ hone Ω P hin hfull
    (fun v hv => ⟨_,hg v hv⟩)⟩

omit [∀ i,Nonempty (A i)] in
theorem ac {k : ℕ} (μ : Measure (Addr A)) [IsFiniteMeasure μ] (Ω : Set (Addr A))
    (F : Addr A→EuclideanSpace ℝ (Fin k)) (hF : Measurable F) (d : ∀ i,A i→ℝ) (pad : ∀ i,A i)
    (D : ℝ) (hD : 0<D) (hd : ∀ i e,d i e≤D) (φ : SchwartzMap (EuclideanSpace ℝ (Fin k)) ℝ)
    (hone : ∫ x,φ x=1) (hc : Covers μ Ω F d pad φ) : (μ.restrict Ω).map F ≪ volume := by
  obtain ⟨P,hm,hr⟩ := regular μ Ω F hF d pad D hD hd φ hone hc
  rw [hm]
  apply Measure.absolutelyContinuous_sum_left
  intro i
  obtain ⟨g,hg,_⟩ := hr i
  rw [hg]; exact withDensity_absolutelyContinuous _ _

omit [Fintype I] [DecidableEq I] [∀ i,Nonempty (A i)] [∀ i,Fintype (A i)]
  [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)] in
theorem bounded_stop {b : ℝ} (hb : 0<b) (d : ∀ i,A i→ℝ) (hd : ∀ i e,b≤d i e) (n : ℕ)
    (i : I) (x : ℕ→A i) : (n:ℝ)≤elapsed (d i) x ⌈(n:ℝ)/b⌉₊ := by
  exact ((div_le_iff₀ hb).mp (Nat.le_ceil _)).trans (elapsed_lower _ _ _ _ (hd i))

/-- The conditional is the disintegration of the actual image measure, not an
unspecified kernel with the expected properties. -/
theorem exact {k : ℕ} [StandardBorelSpace X] [Nonempty X]
    (μ : Measure (Addr A)) [IsFiniteMeasure μ] (Ω : Set (Addr A)) (G : Addr A→X) (hG : Measurable G)
    (f : X→EuclideanSpace ℝ (Fin k)) (hf : Measurable f) (U : Set X) (hU : IsOpen U)
    (hfullU : ∀ᵐ z ∂(μ.restrict Ω).map G,z∈U) (hLip : LocallyLipschitzOn U f)
    (d : ∀ i,A i→ℝ) (pad : ∀ i,A i) (D b : ℝ) (hD : 0<D) (hb : 0<b)
    (hd : ∀ i e,d i e≤D) (hlo : ∀ i e,b≤d i e)
    (φ : SchwartzMap (EuclideanSpace ℝ (Fin k)) ℝ) (hone : ∫ x,φ x=1)
    (hc : Covers μ Ω (f ∘ G) d pad φ) {t : ℝ} (he : exactLocal ((μ.restrict Ω).map G) t)
    (hDiam : ∀ v : Rect A, rectangle v ⊆ Ω → ∃ C:ℝ, 0≤C ∧
      ∀ (n : ℕ), ∀ x∈rectangle v, ∀ z∈rectangle v,
      read d (fun _ => (n:ℝ)) (fun _=>⌈(n:ℝ)/b⌉₊) (bounded_stop hb d hlo n) pad x =
      read d (fun _ => (n:ℝ)) (fun _=>⌈(n:ℝ)/b⌉₊) (bounded_stop hb d hlo n) pad z →
      dist (G z) (G x) ≤ C*Real.exp (-(n:ℝ))) :
    ∀ᵐ y ∂(μ.restrict Ω).map (f ∘ G), exactLocal (condDistrib id f ((μ.restrict Ω).map G) y) (t-k) := by
  let F := f ∘ G
  let ν := μ.restrict Ω
  have hF := hf.comp hG
  have lower := QuantifiedCylinders.lower μ Ω F hF G hG d pad D hD hd
    (fun n _=>⌈(n:ℝ)/b⌉₊) (bounded_stop hb d hlo) φ hone hc he hDiam
  have hAC := ac μ Ω F hF d pad D hD hd φ hone hc
  have upper := LocalObservationUpper.local_upper ν G hG f hf U hU hfullU hLip he hAC
  have hmap := condDistrib_map (ν:=ν) (f:=G) (X:=f) (Y:=id) hf.aemeasurable measurable_id.aemeasurable hG.aemeasurable
  have hcomp := condDistrib_comp (μ:=ν) (Y:=id) (mβ:=inferInstance) F measurable_id.aemeasurable hG
  filter_upwards [lower,upper,hmap,hcomp] with y hlow hup hmap hcomp
  change exactLocal (condDistrib id f (ν.map G) y) (t-k)
  change condDistrib id f (ν.map G) y = condDistrib G F ν y at hmap
  change condDistrib G F ν y = ((condDistrib id F ν).map G) y at hcomp
  rw [hmap,hcomp,Kernel.map_apply _ hG]
  change exactLocal ((condDistrib id F ν y).map G) (t-k)
  filter_upwards [hlow,hup] with z hl hu
  exact tendsto_order.mpr ⟨hl,hu⟩

#print axioms regular
#print axioms exact
end ConditionalPowers.TransferConclusions
