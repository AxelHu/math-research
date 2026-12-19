import ConditionalPowers.OriginalPairRanks
import ConditionalPowers.OriginalStarRankToSource
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Function Filter Topology
namespace ConditionalPowers.OriginalStarBorelPairs
open OriginalChartStrictness
variable {A B X Y Z:Type*} [TopologicalSpace A] [TopologicalSpace B] [MeasurableSpace A] [BorelSpace A] [MeasurableSpace B] [BorelSpace B]
    [SecondCountableTopologyEither A B] [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
private theorem rank_eq {S:Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S] {D:Set S} (o:IsOpen D)
    (M:S→X→L[ℝ]Y) (cont:ContinuousOn M D) (j:ℕ):MeasurableSet {x∈D|Module.finrank ℝ (M x).range=j}:=by
  have low (n:ℕ):MeasurableSet {x:S|x∈D ∧ n≤Module.finrank ℝ (M x).range}:=(OriginalPairRanks.opened D o M cont _ (fun _ _ le h=>h.trans le)).measurableSet
  convert (low j).diff (low (j+1)) using 1
  ext x;change (_ ∧ _=j) ↔ (_ ∧ j≤_) ∧ ¬(_ ∧ j+1≤_)
  aesop (add unsafe (by omega))
/-- Upgrade genuine fixed-centre rank tests and OPEN row motion to joint almost-sure data. No Borel hypothesis on existential choices of charts or orthogonal coordinate systems is imposed. -/
theorem joint {ι:Type*} [Countable ι] (ν:Measure A) [SFinite ν] (μ:Measure B) [SFinite μ] (W S:Set (A×B)) (ow:IsOpen W)
    (P:(A×B)→X→L[ℝ]Y) (J:(A×B)→X→L[ℝ]Z) (cp:ContinuousOn P W) (cj:ContinuousOn J W) (V:ι→Submodule ℝ X) (s:ℕ)
    (sections:∀ᵐ b ∂μ,∀ᵐ a ∂ν,(a,b)∈W ∧ (a,b)∈interior S ∧ ∀ i,rk (P (a,b)) (V i)=min s (rk (J (a,b)) (V i))):
    ∀ᵐ q ∂ν.prod μ,q∈W ∧ q∈interior S ∧ ∀ i,rk (P q) (V i)=min s (rk (J q) (V i)):=by
  let G:=W∩interior S ∩ ⋂ i,⋃ r:ℕ,({q∈W|rk (P q) (V i)=min s r}∩{q∈W|rk (J q) (V i)=r})
  have mg:MeasurableSet G:=by
    apply MeasurableSet.inter (ow.measurableSet.inter isOpen_interior.measurableSet)
    apply MeasurableSet.iInter;intro i;apply MeasurableSet.iUnion;intro r
    exact (rank_eq ow _ (cp.clm_comp continuousOn_const) (min s r)).inter (rank_eq ow _ (cj.clm_comp continuousOn_const) r)
  have good (q:A×B):q∈G ↔ q∈W ∧ q∈interior S ∧ ∀ i,rk (P q) (V i)=min s (rk (J q) (V i)):=by
    constructor
    · rintro ⟨⟨w,m⟩,u⟩;refine ⟨w,m,fun i=>?_⟩
      obtain ⟨r,⟨_,p⟩,_,j⟩:=mem_iUnion.mp (mem_iInter.mp u i);rwa [j]
    · rintro ⟨w,m,h⟩;refine ⟨⟨w,m⟩,mem_iInter.mpr fun i=>mem_iUnion.mpr ⟨_,⟨w,h i⟩,w,rfl⟩⟩
  have h:∀ᵐ b ∂μ,∀ᵐ a ∂ν,(a,b)∈G:=sections.mono fun b hb=>hb.mono fun a ha=>(good (a,b)).2 ha
  have order:= (Measure.ae_ae_comm (p:=fun (a:A) (b:B)=>(a,b)∈G) mg).mpr h
  exact ((Measure.ae_prod_mem_iff_ae_ae_mem mg).mpr order).mono fun q hq=>(good q).1 hq
#print axioms joint
end ConditionalPowers.OriginalStarBorelPairs
