import ConditionalPowers.StoppedProductMixture
import ConditionalPowers.StoppedDoubleDeletion
import ConditionalPowers.ClockFrames
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ConditionalPowers.StoppedAffineProduct
open ClockFrames ClockComposition OrdinaryStop TransferStops PrefixSimilarity PhysicalSimilarityCriterion
  BernoulliPrepend StoppedProductMixture StoppedDoubleDeletion
variable {I : Type*} [Fintype I] [DecidableEq I] {A : I→Type*}
  [∀ i,Fintype (A i)] [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)]
  {T : I→Type*} [∀ i,NormedAddCommGroup (T i)] [∀ i,NormedSpace ℝ (T i)]
  [∀ i,MeasurableSpace (T i)] [∀ i,BorelSpace (T i)]

private theorem iter {A V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : A→V→L[ℝ] V) (b : A→V) (n : ℕ) (z : ℕ→A) (x : V) :
    iterate (fun a y=>b a+L a y) n z x = wordTranslation L b n z+wordLinear L n z x := by
  induction n generalizing z with
  | zero => simp [iterate,wordTranslation,wordLinear]
  | succ n ih =>
    have he : (fun j=>z (j+1))=drop z 1 := funext fun j=>by simp [drop,Nat.add_comm]
    simp only [iterate,Function.comp_apply,ih,he,wordTranslation,wordLinear,ContinuousLinearMap.comp_apply,map_add,add_assoc]

def shift (L : ∀ i,A i→T i→L[ℝ] T i) (b : ∀ i,A i→T i)
    (N : I→ℕ) (pad : ∀ i,A i) (w : Words A N) := fun i=>
      wordTranslation (L i) (b i) (w i).1.val (complete N pad w i)

def frame (L : ∀ i,A i→T i→L[ℝ] T i) (M : ℝ) (N : I→ℕ) (pad : ∀ i,A i)
    (w : Words A N) (x : ∀ i,T i) := fun i=>M • wordLinear (L i) (w i).1.val (complete N pad w i) (x i)

theorem mixture_law (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
    (L : ∀ i,A i→T i→L[ℝ] T i) (b : ∀ i,A i→T i)
    (code : ∀ i,(ℕ→A i)→T i) (hE : ∀ i,Measurable (code i))
    (rec : ∀ i x,code i x=b i (x 0)+L i (x 0) (code i (fun j=>x (j+1))))
    (d : ∀ i,A i→ℝ) (M : ℝ) (hM : 0<M) (N : I→ℕ)
    (hN : ∀ i x,Real.log M≤elapsed (d i) x (N i)) (pad : ∀ i,A i)
    {V : Type*} [MeasurableSpace V] (f : (∀ i,T i)→V) (hf : Measurable f) :
    let E := fun x : Addr A=>fun i=>code i (x i)
    let μ := addressLaw p
    let ξ := μ.map E
    let W := read d (fun _=>Real.log M) N hN pad
    let pw := fun w=>μ.real (W ⁻¹' {w})
    (∀ w,0≤pw w) ∧ ∑ w,pw w=1 ∧
      ξ.map f=mixture pw ξ (fun w x=>f (shift L b N pad w+M⁻¹ • frame L M N pad w x)) := by
  classical
  intro E μ ξ W pw
  have hW : Measurable W := measurable_read _ _ _ _ _
  refine ⟨fun _=>ENNReal.toReal_nonneg,?_,?_⟩
  · have H := sum_measureReal_preimage_singleton (μ:=μ) (f:=W) Finset.univ
      (fun w _=>hW (measurableSet_singleton w))
    simpa [pw] using H
  · let S := fun i (a:A i) (x:T i)=>b i a+L i a x
    have hS (i : I) (a : A i) : Measurable (S i a) := (continuous_const.add (L i a).continuous).measurable
    rw [observed p S hS code hE rec d (fun _=>Real.log M) N hN pad f hf]
    apply Finset.sum_congr rfl
    intro w _
    have he (x : ∀ i,T i) : gword S N pad w x=shift L b N pad w+M⁻¹ • frame L M N pad w x := by
      funext i
      simp only [gword,S,iter,shift,frame,Pi.add_apply,Pi.smul_apply,smul_smul,inv_mul_cancel₀ hM.ne',one_smul]
    simp only [pw,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
    congr 2
    funext x
    exact congrArg f (he x)

#print axioms mixture_law
end ConditionalPowers.StoppedAffineProduct
