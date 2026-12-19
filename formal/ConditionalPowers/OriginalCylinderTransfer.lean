import ConditionalPowers.TransferConclusions
import ConditionalPowers.BernoulliBands
import ConditionalPowers.OpenSourceDimension
import ConditionalPowers.PrefixSimilarity
import Mathlib.Tactic
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
namespace ConditionalPowers.OriginalCylinderTransfer
open OrdinaryStop TransferStops FirstGoodCylinders QuantifiedCylinders BernoulliPrepend BernoulliBands
  PhysicalBandDensity FibreMeasure

private theorem local_comp {Z X Y : Type*} [MetricSpace Z] [MetricSpace X] [MetricSpace Y]
    {G : Z→X} {f : X→Y} {O : Set Z} {U : Set X} (hO : IsOpen O) (hU : IsOpen U)
    (hG : LocallyLipschitzOn O G) (hf : LocallyLipschitzOn U f) :
    LocallyLipschitzOn (O∩G ⁻¹' U) (f ∘ G) := by
  intro z hz
  obtain ⟨Kg,S,hS,hg⟩ := hG hz.1
  obtain ⟨Kf,T,hT,ht⟩ := hf hz.2
  rw [hO.nhdsWithin_eq hz.1] at hS
  rw [hU.nhdsWithin_eq hz.2] at hT
  have hco : ContinuousAt G z := hG.continuousOn.continuousAt (hO.mem_nhds hz.1)
  exact ⟨_,S ∩ G ⁻¹' T,mem_nhdsWithin_of_mem_nhds (inter_mem hS (hco hT)),
    ht.comp (hg.mono inter_subset_left) ((mapsTo_preimage G T).mono_left inter_subset_right)⟩

variable {I : Type*} [Fintype I] [DecidableEq I] {A : I→Type*}
  [∀ i,Nonempty (A i)] [∀ i,Fintype (A i)] [∀ i,TopologicalSpace (A i)]
  [∀ i,DiscreteTopology (A i)] [∀ i,MeasurableSpace (A i)] [∀ i,BorelSpace (A i)]
  {T : I→Type*} [∀ i,MetricSpace (T i)] [∀ i,MeasurableSpace (T i)]
  [∀ i,BorelSpace (T i)] [∀ i,SecondCountableTopology (T i)] [∀ i,Nonempty (T i)]
  [StandardBorelSpace (∀ i,T i)] [HasBesicovitchCovering (∀ i,T i)]
  {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [StandardBorelSpace X]
  [Nonempty X] [SecondCountableTopology X] [HasBesicovitchCovering X]

/-- Lemma 5.1: regular densities on whole cylinders and both original
conditionals, with the actual unnormalized restricted product source. Here
the coordinate coding hypotheses are its one-letter self-similarity rule on
distances and bounded range (isometries/separation are not assumed).
The exact local dimensions of the input laws name dim μ and dim ρ. -/
theorem transfer {k : ℕ} (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
    (d : ∀ i,A i→ℝ) (pad : ∀ i,A i) (D b B : ℝ) (hD : 0<D) (hb : 0<b) (hB : 0≤B)
    (hd : ∀ i a,d i a≤D) (hlo : ∀ i a,b≤d i a) (code : ∀ i,(ℕ→A i)→T i)
    (hdiam : ∀ i x y, dist (code i x) (code i y) ≤ B)
    (hstep : ∀ i (x y : ℕ→A i), x 0=y 0 → dist (code i x) (code i y) ≤
      Real.exp (-d i (x 0))*dist (code i (fun j=>x (j+1))) (code i (fun j=>y (j+1))))
    (G : (∀ i,T i)→X) (hG : Measurable G) (O : Set (∀ i,T i)) (hO : IsOpen O) (hLG : LocallyLipschitzOn O G)
    (f : X→EuclideanSpace ℝ (Fin k)) (hf : Measurable f) (U : Set X) (hU : IsOpen U) (hLf : LocallyLipschitzOn U f)
    (φ : SchwartzMap (EuclideanSpace ℝ (Fin k)) ℝ) (hone : ∫ x,φ x=1) (t r : ℝ) :
    let E := fun x : Addr A=>fun i=>code i (x i)
    let μ := addressLaw p
    let Ω := E ⁻¹' O
    let ξ := (μ.map E).restrict O
    let ρ := ξ.map G
    let F := f ∘ G ∘ E
    (∀ᵐ z ∂ρ,z∈U) → exactLocal (μ.map E) r → exactLocal ρ t →
    (∀ a : ℕ, 0<a → ∃ P : Set (Rect A), (∀ v∈P,rectangle v⊆Ω) ∧
      (∀ᵐ x ∂μ.restrict Ω,x∈⋃ v∈P,rectangle v) ∧
      ∀ v∈P, WeightedGain p v F d pad φ (1/(a:ℝ))) →
    (∃ P : Set (Rect A), ρ.map f = Measure.sum (fun w:{w:Sync A // First P w} =>
      (μ.restrict (fibre w.val)).map F) ∧ ∀ w:{w:Sync A // First P w}, Regular ((μ.restrict (fibre w.val)).map F)) ∧
    (∀ᵐ y ∂ρ.map f, exactLocal (condDistrib id f ρ y) (t-k) ∧
      exactLocal (condDistrib id (f ∘ G) ξ y) (r-k)) := by
  classical
  intro E μ Ω ξ ρ F hUfull hμdim hρ H
  have hξ : exactLocal ξ r := OpenSourceDimension.restrict_open _ hO hμdim
  have hE : Measurable E := measurable_pi_lambda _ fun i=>
    (CompactCodedWords.continuous_code (d i) (code i) B b hB hb (hlo i) (hdiam i) (hstep i)).measurable.comp (measurable_pi_apply i)
  have hF : Measurable F := hf.comp (hG.comp hE)
  have hξeq : (μ.restrict Ω).map E = ξ := (Measure.restrict_map hE hO.measurableSet).symm
  have hρeq : (μ.restrict Ω).map (G ∘ E) = ρ := by rw [←Measure.map_map hG hE,hξeq]
  have hLaw : (μ.restrict Ω).map F = ρ.map f := by
    rw [show F=f ∘ (G ∘ E) from rfl,←Measure.map_map hf (hG.comp hE),hρeq]
  have hc : Covers μ Ω F d pad φ := by
    intro a ha
    obtain ⟨P,hin,hfull,hgain⟩ := H a ha
    exact ⟨P,hin,hfull,fun v hv => gain p v F hF d pad φ _ D hD hd (hgain v hv)⟩
  constructor
  · rw [←hLaw]
    exact TransferConclusions.regular μ Ω F hF d pad D hD hd φ hone hc
  · have h1 := TransferConclusions.exact μ Ω (G ∘ E) (hG.comp hE) f hf U hU (hρeq ▸ hUfull) hLf
      d pad D b hD hb hd hlo φ hone hc (hρeq ▸ hρ) (by
        intro v hv
        obtain ⟨C,hC,H⟩ := CompactCodedWords.diameter d code B b hB hb hlo hdiam hstep G O hLG v hv
        exact ⟨C,hC,fun n x hx z hz h => H n _ _ pad z hz x hx h.symm⟩)
    have hUE : ∀ᵐ z ∂ξ,z∈O∩G ⁻¹' U := by
      have h1 : ∀ᵐ z ∂ξ,z∈O := ae_restrict_mem hO.measurableSet
      have h2 : ∀ᵐ z ∂ξ,G z∈U := ae_of_ae_map hG.aemeasurable hUfull
      exact h1.and h2
    have h2 := TransferConclusions.exact μ Ω E hE (f ∘ G) (hf.comp hG)
      (O∩G ⁻¹' U) (hLG.continuousOn.isOpen_inter_preimage hO hU) (hξeq ▸ hUE) (local_comp hO hU hLG hLf)
      d pad D b hD hb hd hlo φ hone hc (hξeq ▸ hξ) (by
        intro v hv
        refine ⟨B,hB,?_⟩
        intro n x hx z hz hw
        exact (dist_pi_le_iff (mul_nonneg hB (Real.exp_nonneg _))).mpr fun i=>
          CodedStopDiameter.stopped (d i) (code i) B hB (hdiam i) (hstep i) n _ _ (pad i) (z i) (x i) (congrFun hw.symm i))
    change ∀ᵐ y ∂(μ.restrict Ω).map F, exactLocal (condDistrib id f ((μ.restrict Ω).map (G ∘ E)) y) (t-k) at h1
    change ∀ᵐ y ∂(μ.restrict Ω).map F, exactLocal (condDistrib id (f ∘ G) ((μ.restrict Ω).map E) y) (r-k) at h2
    simpa only [hLaw,hρeq,hξeq] using h1.and h2

omit [∀ i, Nonempty (A i)] in
theorem empty_prefix {k : ℕ} (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
    (d : ∀ i,A i→ℝ) (pad : ∀ i,A i) (D : ℝ) (hD : 0<D) (hd : ∀ i a,d i a≤D)
    (F : Addr A→EuclideanSpace ℝ (Fin k)) (hF : Measurable F)
    (φ : SchwartzMap (EuclideanSpace ℝ (Fin k)) ℝ) (hone : ∫ x,φ x=1) (δ : ℝ)
    (h : WeightedGain p (fun _=>[]) F d pad φ δ) :
    Regular ((addressLaw p).map F) := by
  have he : rectangle (fun i : I=>([]:List (A i)))=univ := by ext x; simp [rectangle]
  have hg := gain p _ F hF d pad φ δ D hD hd h
  rw [he,Measure.restrict_univ] at hg
  exact WholeCylinderDensity.whole _ F hF d pad D hD hd φ hone δ hg

#print axioms empty_prefix
#print axioms transfer
end ConditionalPowers.OriginalCylinderTransfer
