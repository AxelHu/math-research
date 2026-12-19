import MultiplicativeConvolutions.StoppedAffineGridEntropy

/-! For an actual stopped word, the fine-minus-tail entropy difference
is its finite-grid mutual information up to the shift ambiguity cost. -/
noncomputable section
namespace MultiplicativeConvolutions.StoppedPrefixGridInformation

open Filter MeasureTheory Set ProbabilityTheory
open MultiplicativeConvolutions.FiniteEntropyChain
open MultiplicativeConvolutions.FiniteEntropyComparison
open MultiplicativeConvolutions.FiniteEntropyConditioning
open MultiplicativeConvolutions.FiniteGridObservationEntropy
open MultiplicativeConvolutions.ActualObservationChain
open MultiplicativeConvolutions.IndependentObservationFibers
open MultiplicativeConvolutions.ActualGridEntropyComparison
open scoped Classical ENNReal BigOperators

variable {X Y W B I : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace W]
  [MeasurableSpace B] [MeasurableSingletonClass W] [MeasurableSingletonClass B]
  [Fintype W] [Fintype B] [Fintype I]

def finiteInformation (Q : Measure X) (w : X→W) (f : X→B) : ℝ :=
  obsEntropy Q f-conditionalEntropy (joint Q w f)

theorem finiteInformation_nonnegative (Q : Measure X) [IsProbabilityMeasure Q]
    (w : X→W) (f : X→B) (hw : Measurable w) (hf : Measurable f) :
    0≤finiteInformation Q w f := by
  let j := joint Q w f
  have hM : total j=1 := by
    change (∑ a,marginal j a)=1
    have e : marginal j=obsWeight Q w := funext (actual_marginal_fst Q w f hw hf)
    rw [e]
    exact obsWeight_sum Q w hw
  have hG : column j=obsWeight Q f := funext (actual_marginal_snd Q w f hw hf)
  have H := row_conditioning_reduces j (fun _ _=>ENNReal.toReal_nonneg)
  change conditionalEntropy j≤total j*entropy _ at H
  simp only [hM,div_one,one_mul,hG] at H
  exact sub_nonneg.mpr H

theorem finiteInformation_symmetric (Q : Measure X) [IsFiniteMeasure Q]
    (w : X→W) (f : X→B) (hw : Measurable w) (hf : Measurable f) :
    finiteInformation Q w f=finiteInformation Q f w := by
  have hFlip : (fun b a=>joint Q w f a b)=joint Q f w := by
    funext b a
    exact congrArg (fun s : Set X=>(Q s).toReal) (by ext x; simp; tauto)
  have hW : marginal (joint Q w f)=obsWeight Q w :=
    funext (actual_marginal_fst Q w f hw hf)
  have hF : marginal (joint Q f w)=obsWeight Q f :=
    funext (actual_marginal_fst Q f w hf hw)
  have h := entropy_joint_chain (joint Q w f) (fun _ _=>ENNReal.toReal_nonneg)
  have k := entropy_joint_chain (fun b a=>joint Q w f a b) (fun _ _=>ENNReal.toReal_nonneg)
  rw [flipped_joint_entropy_eq] at k
  change _=entropy (marginal (joint Q w f))+conditionalEntropy (joint Q w f) at h
  change _=entropy (marginal (fun b a=>joint Q w f a b))+conditionalEntropy (fun b a=>joint Q w f a b) at k
  rw [hW] at h
  rw [hFlip,hF] at k
  have he := h.symm.trans k
  unfold finiteInformation obsEntropy
  linarith only [he]

theorem affine_prefix_grid_information
    (Q : Measure X) [IsProbabilityMeasure Q] (P : Measure W) [IsProbabilityMeasure P]
    (R : Measure Y) [IsProbabilityMeasure R]
    (w : X→W) (hw : Measurable w) (v : X→Y) (hv : Measurable v)
    (hsplit : Q.map (fun x=>(w x,v x))=P.prod R)
    (F : X→I→ℝ) (hF : Measurable F) (U : Y→I→ℝ) (hU : Measurable U)
    (center : W→I→ℝ) {q r : ℝ} (hq : 0<q) (hr : 0<r)
    (haffine : ∀ᵐ x ∂Q,∀ i,F x i=center (w x) i+q⁻¹*U (v x) i)
    (L M : ℕ)
    (hT : ∀ᵐ y ∂R,∀ a i,-(L:ℝ)≤r*U y i+q*r*center a i ∧ r*U y i+q*r*center a i≤(L:ℝ))
    (hM : ∀ᵐ y ∂R,∀ i,-(M:ℝ)≤r*U y i ∧ r*U y i≤(M:ℝ)) :
    let fine := fun x=>floorWord L (fun i=>q*r*F x i)
    let tail := fun y=>floorWord M (fun i=>r*U y i)
    |obsEntropy Q fine-obsEntropy R tail-finiteInformation Q w fine|≤Real.log (5^(Fintype.card I):ℕ) := by
  intro fine tail
  let G (a : W) (y : Y) := floorWord L (fun i=>r*U y i+q*r*center a i)
  have hG (a : W) : Measurable (G a) :=
    (measurable_floorWord L).comp <| measurable_pi_lambda _ fun i=>
      (measurable_const.mul ((measurable_pi_apply i).comp hU)).add measurable_const
  have hEq : ∀ᵐ x ∂Q,fine x=G (w x) (v x) := by
    filter_upwards [haffine] with x hx
    unfold fine G
    congr 1
    funext i
    rw [hx i]
    field_simp
    ring
  have H₀ := conditional_obsEntropy_tail Q w hw v hv P R hsplit fine G hG hEq
  have hFine (a : W) : |obsEntropy R (G a)-obsEntropy R tail|≤Real.log (5^(Fintype.card I):ℕ) := by
    have h := grid_shift_entropy_close R U hU hr (fun _=>0)
      (fun i=>q*r*center a i) M L (by simpa only [add_zero] using hM) (hT.mono fun _ hy=>hy a)
    simpa only [add_zero] using h
  have hMass : ∑ a,(P {a}).toReal=1 := by
    rw [←ENNReal.toReal_sum (fun a _=>measure_ne_top P {a}),sum_measure_singleton]
    simp
  unfold finiteInformation
  have hRewrite : obsEntropy Q fine-obsEntropy R tail-
      (obsEntropy Q fine-conditionalEntropy (joint Q w fine))=
      (∑ a,(P {a}).toReal*obsEntropy R (G a))-obsEntropy R tail := by
    have hf : Measurable fine := (measurable_floorWord L).comp <|
      measurable_pi_lambda _ fun i=>measurable_const.mul ((measurable_pi_apply i).comp hF)
    rw [actual_conditional_entropy Q w fine hw hf,H₀]
    ring
  rw [hRewrite]
  have he : (∑ a,(P {a}).toReal*obsEntropy R (G a))-obsEntropy R tail=
      ∑ a,(P {a}).toReal*(obsEntropy R (G a)-obsEntropy R tail) := by
    simp_rw [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,hMass,one_mul]
  rw [he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp_rw [abs_mul,abs_of_nonneg ENNReal.toReal_nonneg]
  exact (Finset.sum_le_sum fun a _=>mul_le_mul_of_nonneg_left (hFine a) ENNReal.toReal_nonneg).trans_eq
    (by rw [←Finset.sum_mul,hMass,one_mul])

end MultiplicativeConvolutions.StoppedPrefixGridInformation
