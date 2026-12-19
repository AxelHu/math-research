import ConditionalPowers.OriginalCanonicalNull
import ConditionalPowers.OriginalCanonicalCodes
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
noncomputable section
open Set Metric Real MeasureTheory Function
open scoped ENNReal
namespace ConditionalPowers.OriginalSimilarityLaw
open BernoulliPrepend TransferStops StoppedAffineProduct RealStopGeometry NormalizedWordOperator StoppedDoubleDeletion OriginalPulledCone
variable {I : Type*} [Fintype I] [DecidableEq I] {A : I → Type*}
    [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    {T : I → Type*} [∀ i, NormedAddCommGroup (T i)] [∀ i, NormedSpace ℝ (T i)]
    [∀ i, FiniteDimensional ℝ (T i)] [∀ i, MeasurableSpace (T i)]
    [∀ i, BorelSpace (T i)] [∀ i, SecondCountableTopology (T i)]
variable [∀ i,TopologicalSpace (A i)] [∀ i,DiscreteTopology (A i)] [∀ i,BorelSpace (A i)] [∀ i,Nonempty (A i)]
/-- Full self-similar source, stated directly from finite alphabets, original similarities, translations and probabilities. No coding map, decay bounds, analytic nullity or measure regularity needs to be supplied. -/
theorem full (p:∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)] (positive:∀ i a,0<p i {a})
    (L:∀ i,A i→T i→L[ℝ]T i) (b:∀ i,A i→T i) (ratio:∀ i,A i→ℝ)
    (pos:∀ i a,0<ratio i a) (small:∀ i a,ratio i a<1)
    (similarity:∀ i a x,‖L i a x‖=ratio i a*‖x‖)
    (span:∀ i,affineSpan ℝ (Set.range (OriginalCanonicalCodes.code (L i) (b i)))=⊤):
    OriginalNullReadout.All ((addressLaw p).map (RealStopGeometry.eval (fun i=>OriginalCanonicalCodes.code (L i) (b i)))):=by
  classical
  let E:=fun i=>OriginalCanonicalCodes.code (L i) (b i)
  let d:=fun i a=> - log (ratio i a)
  have dp (i) (a):0<d i a:=neg_pos.mpr (log_neg (pos _ _) (small _ _))
  let V:=1+∑ x:Sigma A,(d x.1 x.2)⁻¹
  have vp:0<V:=by dsimp [V];exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun j _=>(inv_pos.mpr (dp j.1 j.2)).le)
  have lower (i) (a):V⁻¹≤d i a:=by
    apply (inv_le_comm₀ vp (dp i a)).mpr
    have le: (d i a)⁻¹≤∑ x:Sigma A,(d x.1 x.2)⁻¹:=Finset.single_le_sum (f:=fun x:Sigma A=>(d x.1 x.2)⁻¹)
      (fun j _=>(inv_pos.mpr (dp j.1 j.2)).le) (Finset.mem_univ (⟨i,a⟩:Sigma A))
    dsimp [V];linarith
  let B:=∑ x:Sigma A,d x.1 x.2
  have nb:0≤B:=Finset.sum_nonneg fun j _=>(dp j.1 j.2).le
  have upper (i) (a):d i a≤B:=Finset.single_le_sum (f:=fun x:Sigma A=>d x.1 x.2)
    (fun j _=>(dp j.1 j.2).le) (Finset.mem_univ (⟨i,a⟩:Sigma A))
  have eq (i) (a) (x):‖L i a x‖=exp (-d i a)*‖x‖:=by simp [d,similarity,exp_log (pos i a)]
  let q:=exp (-V⁻¹)
  have qsmall:q<1:=exp_lt_one_iff.mpr (neg_neg_of_pos (inv_pos.mpr vp))
  have fact (i):Continuous (E i) ∧ ∀ z,E i z=b i (z 0)+L i (z 0) (E i (OriginalCanonicalCodes.tail z)):=by
    letI:CompleteSpace (T i):=FiniteDimensional.complete ℝ _
    apply OriginalCanonicalCodes.system (L i) (b i) (exp_pos _).le qsmall
    intro a x;rw [eq];exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (neg_le_neg (lower i a))) (norm_nonneg _)
  have cont:Continuous (RealStopGeometry.eval E):=continuous_pi fun i=>(fact i).1.comp (continuous_apply i)
  obtain ⟨R,rad⟩:=isCompact_univ.exists_bound_of_continuousOn cont.continuousOn
  exact OriginalSourceNull.fromSpans p L b E (fun i=>(fact i).1.measurable) (fun i=>(fact i).2) d (inv_pos.mpr vp) lower nb upper
    (fun i=>Classical.choice (inferInstance:Nonempty (A i))) eq (fun z=>rad z (mem_univ _)) positive span
#print axioms full
end ConditionalPowers.OriginalSimilarityLaw
