import ConditionalPowers.NestedBlockLaw
import ConditionalPowers.NormalizedCopies
import Mathlib.Tactic
noncomputable section
open Set Finset MeasureTheory Real
open scoped Classical ENNReal RealInnerProductSpace
namespace ConditionalPowers.ProductNodeMass
open ActualBlockCenters ActualBlockUpdate NestedBlockLaw NormalizedCopies
variable {X I U K J V:Type*} [MeasurableSpace X] [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
  [Fintype U] [MeasurableSpace U] [MeasurableSingletonClass U] [Fintype K] [MeasurableSpace K]
  [MeasurableSingletonClass K] [Fintype J] [DecidableEq J]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

omit [Fintype I] [DecidableEq J] in
/-- The product row identity only needs to hold on compatible child
tuples. Off that fibre the next mass is paid by its own parent. -/
theorem tuple_weights (μ:Measure X) [IsFiniteMeasure μ] (W:X→I) (hw:Measurable W) (G:X→K) (hg:Measurable G)
    (par:K→I) (href:∀ x,par (G x)=W x) (T:X→U) (ht:Measurable T) (v:J→I) :
    let prev:=∏ j,μ.real (W ⁻¹' {v j})
    let child:=fun w:J→K=>∏ j,μ.real (G ⁻¹' {w j})
    let p:=fun j=>row (ProbabilityTheory.cond μ (W ⁻¹' {v j})) G T
    ∀ w:J→K,(∀ j,par (w j)=v j) → child w=prev*∏ j,p j (w j) := by
  intro prev child p w hc
  change (∏ j,μ.real (G ⁻¹' {w j}))=_
  rw [show prev*(∏ j,p j (w j))=∏ j,(μ.real (W ⁻¹' {v j})*p j (w j)) from Finset.prod_mul_distrib.symm]
  apply prod_congr rfl;intro j _
  have hs:G ⁻¹' {w j}⊆W ⁻¹' {v j}:=by simpa only [hc j] using NestedBlockLaw.fiber W G par href (w j)
  have hh:=congrArg ENNReal.toReal (ProbabilityTheory.cond_mul_eq_inter (hw (measurableSet_singleton (v j))) (G ⁻¹' {w j}) μ)
  rw [ENNReal.toReal_mul, Set.inter_eq_right.mpr hs] at hh
  change _=μ.real _*row (ProbabilityTheory.cond μ _) G T _
  rw [row_eq _ G hg T ht,mul_comm];exact hh.symm

omit [Fintype I] [DecidableEq J] in
theorem original_child_means (μ:Measure X) [IsFiniteMeasure μ] (W:X→I) (hw:Measurable W) (G:X→K) (hg:Measurable G)
    (par:K→I) (href:∀ x,par (G x)=W x) (T:X→U) (ht:Measurable T) (Z:U→V) (v:J→I) (w:J→K) (s:ℝ)
    (hc:∀ j,par (w j)=v j) :
    let θ:=fun j=>ProbabilityTheory.cond μ (W ⁻¹' {v j})
    let p:=fun j=>row (θ j) G T
    (∏ j,p j (w j))≠0 →
      normalizedPosition (fun j=>inc (θ j) G T Z s) w=s •
        (normalizedPosition (fun _ i=>total (ProbabilityTheory.cond μ (G ⁻¹' {i})) T Z) w-
         normalizedPosition (fun _ i=>total (ProbabilityTheory.cond μ (W ⁻¹' {i})) T Z) v) := by
  intro θ p hp
  have h (j:J):inc (θ j) G T Z s (w j)=s • (total (ProbabilityTheory.cond μ (G ⁻¹' {w j})) T Z-total (θ j) T Z):=by
    have hn:p j (w j)≠0:=fun h=>(hp (prod_eq_zero (mem_univ j) h))
    have hs:G ⁻¹' {w j}⊆W ⁻¹' {v j}:=by simpa only [hc j] using NestedBlockLaw.fiber W G par href (w j)
    have eq:mean (θ j) G T Z (w j)=total (ProbabilityTheory.cond μ (G ⁻¹' {w j})) T Z:=
      (nested μ _ (hw (measurableSet_singleton _)) G hg T ht Z _ hs).2
    rw [inc,if_neg hn,eq]
  simp only [normalizedPosition,h,←Finset.smul_sum,Finset.sum_sub_distrib,smul_sub]
  simp_rw [smul_comm (sqrt (Fintype.card J:ℝ))⁻¹ s]
  rfl
#print axioms tuple_weights
#print axioms original_child_means
end ConditionalPowers.ProductNodeMass
