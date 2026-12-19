import MultiplicativeConvolutions.FinitePathEntropy
import MultiplicativeConvolutions.ActualObservationChain

/-! The finite empirical label law of a path, averaged over paths,
is exactly the common observation law of its stationary coordinates. -/
noncomputable section
namespace MultiplicativeConvolutions.StationarySampledLabels
open MeasureTheory Filter Set
open MultiplicativeConvolutions.FiniteEntropyChain
open MultiplicativeConvolutions.FiniteEntropyConditioning
open MultiplicativeConvolutions.FiniteGridObservationEntropy
open MultiplicativeConvolutions.ActualObservationChain
open MultiplicativeConvolutions.FinitePathEntropy
open scoped Classical BigOperators ENNReal

variable {X A B W Z : Type*} [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace B]
  [MeasurableSpace W] [MeasurableSpace Z] [MeasurableSingletonClass A] [MeasurableSingletonClass B]
  [MeasurableSingletonClass W] [MeasurableSingletonClass Z] [Fintype A] [Fintype B] [Fintype W]

omit [MeasurableSpace Z] [MeasurableSingletonClass Z] in
theorem weight_of_finite_preimage {Y : Type*} (Q : Measure X) [IsFiniteMeasure Q] (v : X→W)
    (hv : Measurable v) (f : W→Y) (y : Y) :
    obsWeight Q (f ∘ v) y=∑ w,if f w=y then obsWeight Q v w else 0 := by
  let S (w : W) := if f w=y then v ⁻¹' {w} else (∅:Set X)
  have hM (w : W) : MeasurableSet (S w) := by
    unfold S
    split
    · exact hv (measurableSet_singleton _)
    · exact MeasurableSet.empty
  have hD : Pairwise (fun a b=>Disjoint (S a) (S b)) := by
    intro a b h
    apply Set.disjoint_left.mpr
    intro x hA hB
    by_cases ha : f a=y <;> by_cases hb : f b=y
    · have h₁ : v x=a := by simpa only [S,if_pos ha,mem_preimage,mem_singleton_iff] using hA
      have h₂ : v x=b := by simpa only [S,if_pos hb,mem_preimage,mem_singleton_iff] using hB
      exact h (h₁.symm.trans h₂)
    · simp [S,hb] at hB
    · simp [S,ha] at hA
    · simp [S,ha] at hA
  have he : (f ∘ v) ⁻¹' {y}=⋃ w,S w := by
    ext x
    simp only [mem_preimage,mem_singleton_iff,Function.comp_apply,mem_iUnion]
    constructor
    · intro h
      refine ⟨v x,?_⟩
      simp [S,h]
    · rintro ⟨w,hw⟩
      by_cases h : f w=y
      · have hh : v x=w := by simpa [S,h] using hw
        exact (congrArg f hh).trans h
      · simp [S,h] at hw
  unfold obsWeight
  rw [he,measure_iUnion hD hM,tsum_fintype,ENNReal.toReal_sum (fun w _=>measure_ne_top Q _)]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : f w=y <;> simp [S,h]

def empiricalJoint {N : ℕ} (w : Fin N→A×B) (a : A) (b : B) : ℝ :=
  ∑ i,if w i=(a,b) then (N:ℝ)⁻¹ else 0

omit [MeasurableSpace A] [MeasurableSpace B] [MeasurableSingletonClass A] [MeasurableSingletonClass B] [Fintype A] [Fintype B] in
theorem empirical_nonneg {N : ℕ} (w : Fin N→A×B) (a : A) (b : B) :
    0≤empiricalJoint w a b := by
  unfold empiricalJoint
  exact Finset.sum_nonneg fun i _=>by split <;> positivity

omit [MeasurableSpace A] [MeasurableSpace B] [MeasurableSingletonClass A] [MeasurableSingletonClass B] in
theorem empirical_total {N : ℕ} (hN : 0<N) (w : Fin N→A×B) :
    ∑ a,marginal (empiricalJoint w) a=1 := by
  simp only [empiricalJoint,marginal]
  rw [Finset.sum_comm]
  have hSum : ∀ b : B, (∑ a : A, ∑ i : Fin N, if w i=(a,b) then (N:ℝ)⁻¹ else 0)=
      ∑ i : Fin N, ∑ a : A, if w i=(a,b) then (N:ℝ)⁻¹ else 0 := fun _=>Finset.sum_comm
  simp_rw [hSum]
  rw [Finset.sum_comm]
  have hSingle (i : Fin N) : (∑ b : B, ∑ a : A, if w i=(a,b) then (N:ℝ)⁻¹ else 0)=(N:ℝ)⁻¹ := by
    rw [Finset.sum_eq_single (w i).2]
    · rw [Finset.sum_eq_single (w i).1]
      · simp
      · intro a _ h
        exact if_neg fun hh=>h (congrArg Prod.fst hh).symm
      · simp
    · intro b _ h
      exact Finset.sum_eq_zero fun a _=>if_neg fun hh=>h (congrArg Prod.snd hh).symm
    · simp
  simp only [hSingle,Finset.sum_const,Fintype.card_fin,Finset.card_univ,nsmul_eq_mul]
  exact mul_inv_cancel₀ (by exact_mod_cast hN.ne')

omit [MeasurableSingletonClass Z] in
theorem empirical_mixture_eq {N : ℕ} (hN : 0<N) (Q : Measure X) [IsFiniteMeasure Q]
    (v : X→Fin N→A×B) (hv : Measurable v) (P : Measure Z) [IsFiniteMeasure P]
    (f : Z→A) (g : Z→B) (hf : Measurable f) (hg : Measurable g)
    (h : ∀ i : Fin N, Q.map (fun x=>v x i)=P.map (fun x=>(f x,g x))) (a : A) (b : B) :
    ∑ w,obsWeight Q v w * empiricalJoint w a b=joint P f g a b := by
  have hWeight (i : Fin N) :
      obsWeight Q (fun x=>v x i) (a,b)=joint P f g a b := by
    change (Q ((fun x=>v x i) ⁻¹' {(a,b)})).toReal =
      (P ((fun x=>(f x,g x)) ⁻¹' {(a,b)})).toReal
    have hV : Measurable (fun x=>v x i) := (measurable_pi_apply i).comp hv
    rw [←Measure.map_apply hV (measurableSet_singleton _),
      h i, Measure.map_apply (hf.prodMk hg) (measurableSet_singleton _)]
  unfold empiricalJoint
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hI (i : Fin N) : (∑ w,obsWeight Q v w*(if w i=(a,b) then (N:ℝ)⁻¹ else 0))=
      joint P f g a b*(N:ℝ)⁻¹ := by
    have hComp : obsWeight Q (fun x=>v x i) (a,b)=∑ w,if w i=(a,b) then obsWeight Q v w else 0 :=
      (weight_of_finite_preimage Q v hv (fun w=>w i) (a,b)).trans (Finset.sum_congr rfl fun w _=>by
        by_cases hq : w i=(a,b) <;> simp [hq])
    rw [←hWeight i,hComp,Finset.sum_mul]
    exact Finset.sum_congr rfl fun w _=>by by_cases hp : w i=(a,b) <;> simp [hp]
  rw [show (∑ i : Fin N, ∑ w,obsWeight Q v w*(if w i=(a,b) then (N:ℝ)⁻¹ else 0))=
      ∑ _ : Fin N,joint P f g a b*(N:ℝ)⁻¹ from Finset.sum_congr rfl fun i _=>hI i]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [mul_comm (joint P f g a b),←mul_assoc,mul_inv_cancel₀ (by exact_mod_cast hN.ne'),one_mul]

end MultiplicativeConvolutions.StationarySampledLabels
