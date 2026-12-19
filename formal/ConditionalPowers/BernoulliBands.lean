import ConditionalPowers.BernoulliPrepend
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal
namespace ConditionalPowers.BernoulliBands
open OrdinaryStop TransferStops FirstGoodCylinders CylinderGain PhysicalBandDensity BernoulliPrepend
  RawCylinderBand BandDeletion BandFiniteMixture
variable {I : Type*} [Fintype I] [DecidableEq I] {A : I→Type*}
  [∀ i,Fintype (A i)] [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

def wordMap (N : I→ℕ) (pad : ∀ i,A i) (w : Words A N) :=
  prepend (fun i=>(w i).1.val) (complete N pad w)

omit [Fintype I] [DecidableEq I] [∀ i,Fintype (A i)] [∀ i,MeasurableSpace (A i)]
  [∀ i,MeasurableSingletonClass (A i)] in
private theorem wordMap_read (d : ∀ i,A i→ℝ) (s : I→ℝ) (N : I→ℕ) (hN : ∀ i x,s i≤elapsed (d i) x (N i))
    (pad : ∀ i,A i) (z : Addr A) : wordMap N pad (read d s N hN pad z) =
      prepend (fun i=>(read d s N hN pad z i).1.val) z := by
  funext x i j
  by_cases h : j<cutIndex (d i) (s i) (N i) (hN i) (z i)
  · have hj := h.trans_le (cutIndex_le (d i) (s i) (N i) (hN i) (z i))
    simp [wordMap,prepend,TransferStops.read,stoppedWord,complete,h,hj]
  · simp [wordMap,prepend,TransferStops.read,stoppedWord,h]

theorem weighted (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
    (F : Addr A→V) (hF : Measurable F) (v : Rect A) (d : ∀ i,A i→ℝ) (s : I→ℝ)
    (N : I→ℕ) (hN : ∀ i x,s i≤elapsed (d i) x (N i)) (pad : ∀ i,A i)
    (hrec : ∀ x y,read d s N hN pad x=read d s N hN pad y → (x∈rectangle v ↔ y∈rectangle v))
    (K : V→ℂ) (w : Words A N) :
    let μ := addressLaw p
    let W := read d s N hN pad
    let S := W ⁻¹' {w} ∩ rectangle v
    bandNorm K (restrictedObs (μ.restrict (rectangle v)) F W w) =
      μ S * bandNorm K (μ.map (F ∘ wordMap N pad w)) := by
  classical
  intro μ W S
  have hC : MeasurableSet (W ⁻¹' {w}) := (measurable_read _ _ _ _ _) (measurableSet_singleton _)
  change bandNorm K (((μ.restrict (rectangle v)).restrict (W ⁻¹' {w})).map F) = _
  rw [Measure.restrict_restrict hC]
  by_cases he : S.Nonempty
  · obtain ⟨z,hz,hv⟩ := he
    have hw : W z = w := hz
    have hs : S = W ⁻¹' {w} := inter_eq_left.mpr fun y hy => (hrec z y (hw.trans hy.symm)).mp hv
    change bandNorm K ((μ.restrict S).map F) = _
    rw [hs,←hw,wordMap_read,stopped_law p d s N hN pad z,Measure.map_smul,
      Measure.map_map hF (measurable_prepend _ _),band_norm_smul K _ (measure_lt_top _ _)]
  · have hs := Set.not_nonempty_iff_eq_empty.mp he
    change bandNorm K ((μ.restrict S).map F) = _
    simp [hs,bandNorm,LocalizedTail.smoothed]

/-- The left side of the manuscript finite-list test is a sum of the
unrestricted observed law after each prefix substitution, with the true prefix
probability as weight; rejected or unreachable words contribute zero. -/
def WeightedGain (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)] (v : Rect A)
    (F : Addr A→V) (d : ∀ i,A i→ℝ) (pad : ∀ i,A i) (φ : SchwartzMap V ℝ) (δ : ℝ) :=
  ∃ (c : ℝ) (C : ℝ≥0) (U : Finset ℝ) (N : ℕ→ℝ→I→ℕ),
  ∃ hN : ∀ j u i x,time j u ≤ elapsed (d i) x (N j u i),
    0<c ∧ (∀ u ∈ U,0<u ∧ u<1/2 ∧ u≤δ) ∧ ∀ᶠ j : ℕ in atTop, ∃ u∈U,
    let W := read d (fun _=>time j u) (N j u) (hN j u) pad
    (∑ w : Words A (N j u),addressLaw p (W ⁻¹' {w} ∩ rectangle v) *
      bandNorm (delta φ ((2:ℝ)^j)) ((addressLaw p).map (F ∘ wordMap (N j u) pad w))) ≤
      (C:ℝ≥0∞)*((2:ℝ≥0∞)^j)^(-c)

theorem gain (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)] (v : Rect A)
    (F : Addr A→V) (hF : Measurable F) (d : ∀ i,A i→ℝ) (pad : ∀ i,A i) (φ : SchwartzMap V ℝ)
    (δ D : ℝ) (hD : 0<D) (hd : ∀ i e,d i e≤D) (h : WeightedGain p v F d pad φ δ) :
    HasGain ((addressLaw p).restrict (rectangle v)) F d pad φ δ := by
  obtain ⟨c,C,U,N,hN,hc,hU,hg⟩ := h
  refine ⟨c,C,U,N,hN,hc,hU,?_⟩
  filter_upwards [hg,FixedDescendant.late v D hD.le] with j hj hlate
  obtain ⟨u,hu,hj⟩ := hj
  refine ⟨u,hu,le_trans (le_of_eq (Finset.sum_congr rfl fun w _=>?_)) hj⟩
  exact weighted p F hF v d (fun _=>time j u) (N j u) (hN j u) pad
    (FixedDescendant.recognizes v d _ _ _ pad D hD hd (hlate u (hU u hu).2.1.le)) _ w

#print axioms weighted
#print axioms gain
end ConditionalPowers.BernoulliBands
