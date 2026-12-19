import ConditionalPowers.OriginalProjectedPieces
import ConditionalPowers.OriginalProjectionFibres
import ConditionalPowers.OriginalPlaneCoarea
import Mathlib.Tactic
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal Topology
namespace ConditionalPowers.OriginalPlaneSetPassage
open FibreMeasure
variable {Z:Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z] [StandardBorelSpace Z]
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [mE:MeasurableSpace E] [bE:BorelSpace E]
/-- Exactly the two measure conclusions used by the set argument. -/
def GoodFor (ρ:Measure Z) [IsFiniteMeasure ρ] (d:ℝ) (P:Z→L[ℝ]E):Prop:=
  ρ.map P≪volume ∧ ∀ᵐ y ∂ρ.map P,exactLocal (condDistrib id P ρ y) d
def LawFor (Y:Set Z) (c:ℝ≥0∞) (P:Z→L[ℝ]E):Prop:=
  0<volume (P '' Y) ∧ essSup (fun z=>dimH (Y∩P ⁻¹' {z})) (volume:Measure E)=c
omit [FiniteDimensional ℝ Z] [BorelSpace Z] in
/-- Erase only the *extra* information in the full plane law: there is
no AC, positivity or essential-supremum assumption on an image set. -/
theorem good_gen {J S X:Type*} [MeasurableSpace S] [MetricSpace X] [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    (I:J→Type*) [∀ j,Countable (I j)] (ν:Measure X) [IsFiniteMeasure ν] (G:X→Z) (A:S→Z)
    (w:∀ j,I j→Measure S) (d s:ℝ) (P:Z→L[ℝ]E)
    (law:OriginalProjectedPieces.Law I ν G A w d s P):GoodFor (ν.map G) d P:=by
  obtain ⟨⟨j,pieces,reg⟩,ed⟩:=law
  refine ⟨?_,ed.mono fun _ h=>h.1⟩
  rw [pieces];apply Measure.absolutelyContinuous_sum_left;intro i
  obtain ⟨g,eq,_⟩:=reg i
  rw [eq];exact withDensity_absolutelyContinuous _ _
/-- All approximants are actual probability measures on compact subsets
of Y. Taking a limiting dimension does not require an extremal fibre at
one point or a measurable Hausdorff-dimension function. -/
theorem pass_gen {k:ℕ} (Y:Set Z) (P:Z→L[ℝ]E) (rank:Module.finrank ℝ E=k)
    (μ:ℕ→Measure Z) [∀ n,IsProbabilityMeasure (μ n)] (C:ℕ→Set Z) (hc:∀ n,IsCompact (C n))
    (sub:∀ n,C n⊆Y) (car:∀ n,∀ᵐ x ∂μ n,x∈C n)
    (t:ℝ) (dim:dimH Y=ENNReal.ofReal t) (d:ℕ→ℝ) (lim:Tendsto d atTop (𝓝 t))
    (good:∀ n,GoodFor (μ n) (d n-k) P):LawFor Y (ENNReal.ofReal (t-k)) P:=by
  have h n:=OriginalProjectionFibres.lower (μ n) P P.continuous (volume:Measure E) (good n).1 Y (C n) (hc n) (sub n) (car n) (d n-k) (good n).2
  refine ⟨(h 0).1,le_antisymm ?_ ?_⟩
  · have hf:LocallyLipschitzOn Y P:=by intro x _;exact ⟨_,univ,Filter.univ_mem,P.lipschitz.lipschitzOnWith⟩
    have eq:ENNReal.ofReal t-(k:ℝ≥0∞)=ENNReal.ofReal (t-k):=by rw [ENNReal.ofReal_sub _ (Nat.cast_nonneg k)];simp
    exact (OriginalPlaneCoarea.upper rank Y P hf).trans_eq ((congrArg (fun a:ℝ≥0∞=>a-k) dim).trans eq)
  · exact le_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (lim.sub_const (k:ℝ))) (Eventually.of_forall fun n=>(h n).2)

def Good (ρ:Measure Z) [IsFiniteMeasure ρ] (d:ℝ) (K:Submodule ℝ Z):Prop:=
  letI : MeasurableSpace K:=borel K
  letI : BorelSpace K:=⟨rfl⟩
  GoodFor (E:=K) (mE:=borel K) (bE:=⟨rfl⟩) ρ d K.orthogonalProjection
def SetLaw (Y:Set Z) (c:ℝ≥0∞) (K:Submodule ℝ Z):Prop:=
  letI : MeasurableSpace K:=borel K
  letI : BorelSpace K:=⟨rfl⟩
  LawFor (E:=K) (mE:=borel K) (bE:=⟨rfl⟩) Y c K.orthogonalProjection
omit [BorelSpace Z] in
theorem good_of_law {J S X:Type*} [MeasurableSpace S] [MetricSpace X] [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    (I:J→Type*) [∀ j,Countable (I j)] (ν:Measure X) [IsFiniteMeasure ν] (G:X→Z) (A:S→Z) (w:∀ j,I j→Measure S) (d s:ℝ) (K:Submodule ℝ Z)
    (law:OriginalProjectedPieces.PlaneLaw I ν G A w d s K):Good (ν.map G) d K:=by
  letI : MeasurableSpace K:=borel K
  letI : BorelSpace K:=⟨rfl⟩
  exact good_gen (E:=K) (mE:=borel K) (bE:=⟨rfl⟩) I ν G A w d s K.orthogonalProjection law
theorem pass {k:ℕ} (Y:Set Z) (K:Submodule ℝ Z) (rank:Module.finrank ℝ K=k)
    (μ:ℕ→Measure Z) [∀ n,IsProbabilityMeasure (μ n)] (C:ℕ→Set Z) (hc:∀ n,IsCompact (C n))
    (sub:∀ n,C n⊆Y) (car:∀ n,∀ᵐ x ∂μ n,x∈C n) (t:ℝ) (dim:dimH Y=ENNReal.ofReal t) (d:ℕ→ℝ) (lim:Tendsto d atTop (𝓝 t))
    (good:∀ n,Good (μ n) (d n-k) K):SetLaw Y (ENNReal.ofReal (t-k)) K:=by
  letI : MeasurableSpace K:=borel K
  letI : BorelSpace K:=⟨rfl⟩
  exact pass_gen (E:=K) (mE:=borel K) (bE:=⟨rfl⟩) Y K.orthogonalProjection rank μ C hc sub car t dim d lim good
#print axioms good_of_law
#print axioms pass
end ConditionalPowers.OriginalPlaneSetPassage
