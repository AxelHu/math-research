import ConditionalPowers.NormalizedWordOperator
import ConditionalPowers.PhysicalSimilarityCriterion
import Mathlib.Tactic
noncomputable section
open Set MeasureTheory Metric Real
open scoped ENNReal
namespace ConditionalPowers.OriginalStoppedCylinder
open OrdinaryStop TransferStops ClockFrames ClockComposition PrefixSimilarity PhysicalSimilarityCriterion
    BernoulliPrepend StoppedAffineProduct NormalizedWordOperator
variable {I:Type*} [Fintype I] {A T:I→Type*} [∀ i,NormedAddCommGroup (T i)] [∀ i,NormedSpace ℝ (T i)]
private theorem oneWord {A V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (L:A→V→L[ℝ]V)
    (b:A→V) (n:ℕ) (z:ℕ→A) (x:V):iterate (fun a y=>b a+L a y) n z x=wordTranslation L b n z+wordLinear L n z x:=by
  induction n generalizing z with
  | zero=>simp [iterate,wordTranslation,wordLinear]
  | succ n ih=>
    have e:(fun j=>z (j+1))=drop z 1:=funext fun j=>by simp [drop,Nat.add_comm]
    simp only [iterate,Function.comp_apply,ih,e,wordTranslation,wordLinear,ContinuousLinearMap.comp_apply,map_add,add_assoc]
omit [Fintype I] in
/-- The exact coordinate map in the physical transfer test, at all
words (including null words). -/
theorem actual (L:∀ i,A i→T i→L[ℝ]T i) (b:∀ i,A i→T i) (N:I→ℕ) (pad:∀ i,A i) (w:Words A N)
    (t:ℝ) (x:∀ i,T i):gword (fun i a y=>b i a+L i a y) N pad w x=
    shift L b N pad w+exp (-t) • op L (exp t) N pad w x:=by
  funext i
  rw [op_apply]
  simp only [gword,oneWord,shift,frame,Pi.add_apply,Pi.smul_apply,smul_smul,exp_neg,inv_mul_cancel₀ (exp_pos t).ne',one_smul]
/-- Positive original restricted word mass supplies a real address in
the rectangle and a contracting stopped frame. No arbitrary enumeration
word is assumed to have the overshoot property. -/
theorem witnessed [∀ i,MeasurableSpace (A i)] (μ:Measure (Addr A)) (B:Set (Addr A))
    (L:∀ i,A i→T i→L[ℝ]T i) (d:∀ i,A i→ℝ) (pad:∀ i,A i)
    (hL:∀ i a x,‖L i a x‖=exp (-d i a)*‖x‖) (t:ℝ) (ht:0≤t)
    (N:I→ℕ) (hN:∀ i x,t≤elapsed (d i) x (N i)) (w:Words A N)
    (hw:μ ((read d (fun _=>t) N hN pad) ⁻¹' {w} ∩ B)≠0):
    (∃ z∈B,read d (fun _=>t) N hN pad z=w) ∧
      op L (exp t) N pad w∈frames L d pad ∧ ‖op L (exp t) N pad w‖≤1:=by
  obtain ⟨z,hz⟩:=nonempty_of_measure_ne_zero hw
  have eq:read d (fun _=>t) N hN pad z=w:=hz.1
  have fr:op L (exp t) N pad w∈frames L d pad:=by
    refine ⟨exp t,one_le_exp ht,N,fun i x=>?_,z,?_⟩
    · rw [log_exp];exact hN i x
    · apply congrArg (op L (exp t) N pad)
      rw [←eq]
      congr 1
      funext i
      exact (log_exp t).symm
  exact ⟨⟨z,hz.2,eq⟩,fr,by simpa only [mem_closedBall,dist_zero_right] using bounded L d pad hL fr⟩
#print axioms actual
#print axioms witnessed
end ConditionalPowers.OriginalStoppedCylinder
