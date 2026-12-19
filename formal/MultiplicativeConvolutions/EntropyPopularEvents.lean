import MultiplicativeConvolutions.PopularEntropyCells
import MultiplicativeConvolutions.ScalarEntropyDimension
/-! A uniform positive lower bound for measurable popular-cell events conflicts with their almost-sure eventual absence. -/
noncomputable section
namespace MultiplicativeConvolutions.EntropyPopularEvents
open Set MeasureTheory Filter Topology
open MultiplicativeConvolutions.PopularEntropyCells MultiplicativeConvolutions.FiniteGridObservationEntropy
open MultiplicativeConvolutions.FiniteEntropyChain
open scoped ENNReal Classical
variable {X A : Type*} [MeasurableSpace X] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
theorem no_eventual_escape (μ : Measure X) [IsFiniteMeasure μ] (S : ℕ→Set X) (hm : ∀ i,MeasurableSet (S i)) {c : ℝ≥0∞}
    (h : ∀ n,c≤μ (S n)) (he : ∀ᵐ x ∂μ,∀ᶠ n in atTop,x∉S n) : c=0:=by
  let U (n : ℕ):=⋃ k≥n,S k
  have hmU (n) : MeasurableSet (U n):=MeasurableSet.iUnion (fun k=>MeasurableSet.iUnion (fun _=>hm k))
  have hmono : Antitone U:=by
    intro i j hij x hx
    obtain ⟨k,hk,hx⟩:=Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨k,hij.trans hk,hx⟩
  have hz : μ (⋂ n,U n)=0:=by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [he] with x hx hh
    obtain ⟨n,hn⟩:=eventually_atTop.mp hx
    obtain ⟨k,hk,hx⟩:=Set.mem_iUnion₂.mp ((Set.mem_iInter.mp hh) n)
    exact hn k hk hx
  rw [hmono.measure_iInter (fun n=>(hmU n).nullMeasurableSet) ⟨0,measure_ne_top _ _⟩] at hz
  apply nonpos_iff_eq_zero.mp
  rw [←hz]
  exact le_iInf (fun n=>(h n).trans (measure_mono (fun x hx=>Set.mem_iUnion₂.mpr ⟨n,le_rfl,hx⟩)))
omit [Fintype A] in
theorem real_label_mass (μ : Measure X) [IsProbabilityMeasure μ] (f : X→A) (hf : Measurable f) (T : Finset A) :
    μ.real (f ⁻¹' (T:Set A))=∑ i∈T,obsWeight μ f i:=by
  unfold Measure.real obsWeight
  rw [←sum_measure_preimage_singleton T (fun i _=>hf (measurableSet_singleton i))]
  rw [ENNReal.toReal_sum (fun _ _=>measure_ne_top _ _)]
theorem popular_mass (μ : Measure X) [IsProbabilityMeasure μ] (f : X→A) (hf : Measurable f) {a : ℝ} (ha : 0<a) :
    1-obsEntropy μ f/a≤μ.real (f ⁻¹' ((popular (obsWeight μ f) a):Set A)):=by
  rw [real_label_mass μ f hf]
  exact (popular_bounds _ (fun _=>ENNReal.toReal_nonneg) (obsWeight_sum μ f hf) ha).2
end MultiplicativeConvolutions.EntropyPopularEvents
