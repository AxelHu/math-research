import MultiplicativeConvolutions.FairBitCoarsenedInformation
import MultiplicativeConvolutions.ConditionalNestedIncrement
import MultiplicativeConvolutions.FinitePathEntropy
import MultiplicativeConvolutions.ActualObservationChain

/-! For a common suffix, a coarse readout tells a fair bit at most
the probability that the two coupled labels differ times log 2. -/
noncomputable section
namespace MultiplicativeConvolutions.CoarseBitAgreement
open MeasureTheory Set Filter
open MultiplicativeConvolutions.FiniteObservationCoarsening
open MultiplicativeConvolutions.FiniteEntropyChain
open MultiplicativeConvolutions.FiniteEntropyComparison
open MultiplicativeConvolutions.FiniteEntropyConditioning
open MultiplicativeConvolutions.FairBitCoarsenedInformation
open MultiplicativeConvolutions.FinitePathEntropy
open MultiplicativeConvolutions.FiniteGridObservationEntropy
open MultiplicativeConvolutions.ActualObservationChain
open scoped Classical BigOperators ENNReal

variable {A : Type*} [Fintype A]

def fixedPairBit (a b : A) (v : A) (i : Bool) : ℝ :=
  if v=(if i then a else b) then 1/2 else 0

omit [Fintype A] in
theorem fixedPairBit_nonnegative (a b v : A) (i : Bool) : 0≤fixedPairBit a b v i := by
  unfold fixedPairBit
  by_cases h : v=(if i then a else b) <;> simp [h]

theorem fixedPairBit_equal (a : A) :
    conditionalEntropy (fixedPairBit a a)=Real.log 2 := by
  unfold conditionalEntropy
  rw [Finset.sum_eq_single a]
  · have hM : marginal (fixedPairBit a a) a=1 := by
      rw [marginal,Fintype.sum_bool]
      norm_num [fixedPairBit]
    have hCond (v : Bool) : cond (fixedPairBit a a) a v=(1:ℝ)/2 := by
      cases v <;> simp [FiniteEntropyChain.cond,fixedPairBit,hM]
    rw [hM,one_mul,entropy,Fintype.sum_bool,hCond,hCond]
    norm_num [entropyTerm,Real.log_div]
    ring
  · intro v _ h
    have h0 : marginal (fixedPairBit a a) v=0 := by
      rw [marginal,Fintype.sum_bool]
      simp [fixedPairBit,h]
    simp [h0]
  · simp

theorem fixedPairBit_distinct (a b : A) (h : a≠b) :
    conditionalEntropy (fixedPairBit a b)=0 := by
  apply MultiplicativeConvolutions.ConditionalNestedIncrement.conditional_entropy_determined _
    (fixedPairBit_nonnegative a b) (fun v=>decide (v=a))
  intro v i hi
  cases i
  · have H : v≠b := fun hv=>hi (by subst v; simp [Ne.symm h])
    simp [fixedPairBit,H]
  · have H : v≠a := fun hv=>hi (by subst v; simp)
    simp [fixedPairBit,H]

theorem fixedPairBit_entropy (a b : A) :
    conditionalEntropy (fixedPairBit a b)=if a=b then Real.log 2 else 0 := by
  by_cases h : a=b
  · subst b
    simpa only [if_pos rfl] using fixedPairBit_equal a
  · rw [if_neg h,fixedPairBit_distinct a b h]

set_option maxHeartbeats 1300000 in
theorem bit_information_le_coupled_mismatch
    (W : A→A→ℝ) (hW : ∀ a b,0≤W a b) (hMass : ∑ a,∑ b,W a b=1)
    (p q : A→ℝ) (hp : ∀ a,(∑ b,W a b)=p a) (hq : ∀ b,(∑ a,W a b)=q b) :
    fairBitInformation p q≤(∑ a,∑ b,if a≠b then W a b else 0)*Real.log 2 := by
  let D (w : A×A) (v : A) (i : Bool) := fixedPairBit w.1 w.2 v i
  have h := average_conditional_entropy_le_mixture (fun w : A×A=>W w.1 w.2)
    (fun w=>hW w.1 w.2) D (fun w=>fixedPairBit_nonnegative _ _)
  have hMix : (fun v i=>∑ w : A×A,W w.1 w.2*D w v i)=fairBitJoint p q := by
    funext v i
    rw [Fintype.sum_prod_type]
    cases i
    · simp only [D,fixedPairBit,fairBitJoint,Bool.false_eq_true,if_false]
      rw [Finset.sum_comm,←hq v]
      have hOne (a : A) : (∑ b,W b a*(if v=a then (1:ℝ)/2 else 0))=
          (∑ b,W b a)*(if v=a then (1:ℝ)/2 else 0) := (Finset.sum_mul _ _ _).symm
      simp_rw [hOne]
      rw [Finset.sum_eq_single v]
      · simp [div_eq_mul_inv]
      · intro a _ ha
        simp [Ne.symm ha]
      · simp
    · simp only [D,fixedPairBit,fairBitJoint,if_true]
      rw [←hp v]
      have hOne (a : A) : (∑ b,W a b*(if v=a then (1:ℝ)/2 else 0))=
          (∑ b,W a b)*(if v=a then (1:ℝ)/2 else 0) := (Finset.sum_mul _ _ _).symm
      simp_rw [hOne]
      rw [Finset.sum_eq_single v]
      · simp [div_eq_mul_inv]
      · intro a _ ha
        simp [Ne.symm ha]
      · simp
  rw [hMix,Fintype.sum_prod_type] at h
  simp only [D,fixedPairBit_entropy] at h
  have hSum : (∑ a,∑ b,W a b*(if a=b then Real.log 2 else 0))+
      (∑ a,∑ b,if a≠b then W a b else 0)*Real.log 2=Real.log 2 := by
    simp_rw [Finset.sum_mul,←Finset.sum_add_distrib]
    have hz (a b : A) : W a b*(if a=b then Real.log 2 else 0)+
        (if a≠b then W a b else 0)*Real.log 2=W a b*Real.log 2 := by
      by_cases e : a=b <;> simp [e]
    simp only [hz,←Finset.sum_mul,hMass,one_mul]
  unfold fairBitInformation
  linarith only [h,hSum]

variable {X : Type*} [MeasurableSpace X] [MeasurableSpace A] [MeasurableSingletonClass A]

theorem actual_bit_information_le_shared_suffix_disagreement
    (Q : Measure X) [IsProbabilityMeasure Q] (f g : X→A)
    (hf : Measurable f) (hg : Measurable g) :
    fairBitInformation (obsWeight Q f) (obsWeight Q g)≤Q.real {x | f x≠g x}*Real.log 2 := by
  let W := joint Q f g
  have hW (a b) : 0≤W a b := ENNReal.toReal_nonneg
  have hL (a) : (∑ b,W a b)=obsWeight Q f a := actual_marginal_fst Q f g hf hg a
  have hR (b) : (∑ a,W a b)=obsWeight Q g b := actual_marginal_snd Q f g hf hg b
  have hMass : ∑ a,∑ b,W a b=1 := by simp_rw [hL]; exact obsWeight_sum Q f hf
  have H := bit_information_le_coupled_mismatch W hW hMass (obsWeight Q f) (obsWeight Q g) hL hR
  let S (ab : A×A) : Set X := if ab.1≠ab.2 then (fun x=>(f x,g x)) ⁻¹' {ab} else ∅
  have hU : (⋃ ab,S ab)={x | f x≠g x} := by
    ext x
    constructor
    · intro h
      obtain ⟨ab,hab⟩ := mem_iUnion.mp h
      by_cases hd : ab.1≠ab.2
      · have he : (f x,g x)=ab := by simpa [S,hd] using hab
        exact fun hEq=>hd (((Prod.mk.inj (show (f x,g x)=(ab.1,ab.2) from he)).1).symm.trans
          (hEq.trans (Prod.mk.inj (show (f x,g x)=(ab.1,ab.2) from he)).2))
      · simp [S,hd] at hab
    · intro h
      exact mem_iUnion.mpr ⟨(f x,g x),by simp [S,show f x≠g x from h]⟩
  have hS (ab : A×A) : MeasurableSet (S ab) := by
    unfold S
    split
    · exact (hf.prodMk hg) (measurableSet_singleton _)
    · exact MeasurableSet.empty
  have hPair : Pairwise (fun a b=>Disjoint (S a) (S b)) := by
    intro a b hab
    apply Set.disjoint_left.mpr
    intro x ha hb
    by_cases h1 : a.1≠a.2 <;> by_cases h2 : b.1≠b.2
    · have hA : (f x,g x)=a := by simpa [S,h1] using ha
      have hB : (f x,g x)=b := by simpa [S,h2] using hb
      exact hab (hA.symm.trans hB)
    · simp [S,h2] at hb
    · simp [S,h1] at ha
    · simp [S,h1] at ha
  have hM : Q.real {x | f x≠g x}=∑ a,∑ b,if a≠b then W a b else 0 := by
    rw [←hU,Measure.real,measure_iUnion hPair hS,tsum_fintype,
      ENNReal.toReal_sum (fun _ _=>measure_ne_top Q _),Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _=>Finset.sum_congr rfl fun b _=>?_
    by_cases h : a=b <;> simp [S,h,W,joint,obsWeight]
  rw [hM]
  exact H

end MultiplicativeConvolutions.CoarseBitAgreement
