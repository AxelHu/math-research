import ConditionalPowers.OriginalCylinderTransfer
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal
namespace ConditionalPowers.PhysicalSimilarityCriterion
open TransferStops OrdinaryStop FirstGoodCylinders BernoulliPrepend BernoulliBands
  CylinderGain PhysicalBandDensity BandDeletion PrefixSimilarity
variable {I : Type*} [Fintype I] [DecidableEq I] {A : I→Type*}
  [∀ i,Fintype (A i)] [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)]
  {T : I→Type*} [∀ i,MeasurableSpace (T i)]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

omit [Fintype I] [DecidableEq I] [∀ i,Fintype (A i)] [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)] in
theorem horizon {b : ℝ} (hb : 0<b) (d : ∀ i,A i→ℝ) (hd : ∀ i a,b≤d i a) (t : ℝ) (i : I) (x : ℕ→A i) :
    t≤elapsed (d i) x ⌈t/b⌉₊ := ((div_le_iff₀ hb).mp (Nat.le_ceil _)).trans (elapsed_lower _ _ _ _ (hd i))

def gword (S : ∀ i,A i→T i→T i) (N : I→ℕ) (pad : ∀ i,A i) (w : Words A N) (x : ∀ i,T i) :=
    fun i=>iterate (S i) (w i).1.val (complete N pad w i) (x i)

omit [Fintype I] [DecidableEq I] [∀ i,Fintype (A i)] [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)] in
private theorem iterate_measurable (S : ∀ i,A i→T i→T i) (hS : ∀ i a,Measurable (S i a))
    (i : I) (n : ℕ) (z : ℕ→A i) : Measurable (iterate (S i) n z) := by
  induction n generalizing z with
  | zero => exact measurable_id
  | succ n ih => exact (hS i _).comp (ih _)

omit [Fintype I] [DecidableEq I] [∀ i,Fintype (A i)] [∀ i,MeasurableSingletonClass (A i)]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V] in
theorem actual_word (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
    (S : ∀ i,A i→T i→T i) (hS : ∀ i a,Measurable (S i a))
    (code : ∀ i,(ℕ→A i)→T i) (hE : ∀ i, Measurable (code i))
    (rec : ∀ i x,code i x=S i (x 0) (code i (fun j=>x (j+1))))
    (f : (∀ i,T i)→V) (hf : Measurable f) (N : I→ℕ) (pad : ∀ i,A i) (w : Words A N) :
    let E := fun x : Addr A=>fun i=>code i (x i)
    let μ := addressLaw p
    μ.map ((f ∘ E) ∘ wordMap N pad w) = (μ.map E).map (f ∘ gword S N pad w) := by
  intro E μ
  have hme : Measurable E := measurable_pi_lambda _ fun i=>(hE i).comp (measurable_pi_apply i)
  have hm : Measurable (gword S N pad w) := measurable_pi_lambda _ fun i=>
    (iterate_measurable S hS i _ _).comp (measurable_pi_apply i)
  rw [Measure.map_map (hf.comp hm) hme]
  apply congrArg (fun H => μ.map H)
  funext x
  exact congrArg f (tuple S code rec _ _ x)

/-- Literal finite rational list, shortest threshold hit, original prefix
weights and the unrestricted geometric product law after the actual similarity
of the word. The ceiling merely bounds an enumeration of the shortest hits. -/
def TestWith (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)] (S : ∀ i,A i→T i→T i)
    (code : ∀ i,(ℕ→A i)→T i) (v : Rect A) (f : (∀ i,T i)→V) (d : ∀ i,A i→ℝ)
    (pad : ∀ i,A i) {b : ℝ} (hb : 0<b) (hd : ∀ i a,b≤d i a) (Δ : ℝ→V→ℂ) (δ : ℝ) :=
  let μ := addressLaw p
  let ξ := μ.map (fun x : Addr A=>fun i=>code i (x i))
  ∃ (c : ℝ) (C : ℝ≥0) (U : Finset ℚ),
    0<c ∧ (∀ u∈U, 0<(u:ℝ) ∧ (u:ℝ)<1/2 ∧ (u:ℝ)<δ) ∧ ∀ᶠ j : ℕ in atTop, ∃ u∈U,
      let t := time j (u:ℝ)
      let N := fun _ : I=>⌈t/b⌉₊
      let W := read d (fun _=>t) N (horizon hb d hd t) pad
      (∑ w : Words A N, μ (W ⁻¹' {w} ∩ rectangle v) *
        bandNorm (Δ ((2:ℝ)^j)) (ξ.map (f ∘ gword S N pad w))) ≤
          (C:ℝ≥0∞)*((2:ℝ≥0∞)^j)^(-c)

def Test (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)] (S : ∀ i,A i→T i→T i)
    (code : ∀ i,(ℕ→A i)→T i) (v : Rect A) (f : (∀ i,T i)→V) (d : ∀ i,A i→ℝ)
    (pad : ∀ i,A i) {b : ℝ} (hb : 0<b) (hd : ∀ i a,b≤d i a) (φ : SchwartzMap V ℝ) (δ : ℝ) :=
  TestWith p S code v f d pad hb hd (delta φ) δ

omit [∀ i,MeasurableSingletonClass (A i)] in
theorem from_test (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
    (S : ∀ i,A i→T i→T i) (hS : ∀ i a,Measurable (S i a)) (code : ∀ i,(ℕ→A i)→T i)
    (hE : ∀ i,Measurable (code i)) (rec : ∀ i x,code i x=S i (x 0) (code i (fun j=>x (j+1))))
    (v : Rect A) (f : (∀ i,T i)→V) (hf : Measurable f) (d : ∀ i,A i→ℝ)
    (pad : ∀ i,A i) {b : ℝ} (hb : 0<b) (hd : ∀ i a,b≤d i a) (φ : SchwartzMap V ℝ) (δ : ℝ)
    (H : Test p S code v f d pad hb hd φ δ) :
    WeightedGain p v (f ∘ fun x : Addr A=>fun i=>code i (x i)) d pad φ δ := by
  classical
  obtain ⟨c,C,U,hc,hu,h⟩ := H
  let N (j : ℕ) (u : ℝ) := fun _ : I=>⌈time j u/b⌉₊
  refine ⟨c,C,U.image (fun (u:ℚ)=>(u:ℝ)),N,(fun j u=>horizon hb d hd (time j u)),hc,?_,?_⟩
  · intro u hu'
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hu'
    exact ⟨(hu q hq).1,(hu q hq).2.1,(hu q hq).2.2.le⟩
  · filter_upwards [h] with j hj
    obtain ⟨q,hq,hj⟩ := hj
    refine ⟨(q:ℝ),Finset.mem_image_of_mem _ hq,?_⟩
    simpa only [actual_word p S hS code hE rec f hf] using hj

#print axioms actual_word
#print axioms from_test
end ConditionalPowers.PhysicalSimilarityCriterion
