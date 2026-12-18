import MultiplicativeConvolutions.FiniteGridObservationEntropy

/-! The finite Shannon inequalities applied to actual joint observations:
point probabilities, their marginals, and the conditional law on a
finite observation fiber, including zero-probability fibers. -/
noncomputable section
namespace MultiplicativeConvolutions.ActualObservationChain

open Filter MeasureTheory Set
open MultiplicativeConvolutions.FiniteEntropyChain
open MultiplicativeConvolutions.FiniteEntropyComparison
open MultiplicativeConvolutions.FiniteEntropyConditioning
open MultiplicativeConvolutions.FiniteCoarseFineEntropy
open MultiplicativeConvolutions.FiniteGridObservationEntropy
open scoped Classical ENNReal BigOperators
variable {X A B W : Type*} [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace B]
  [MeasurableSpace W] [MeasurableSingletonClass A] [MeasurableSingletonClass B]
  [MeasurableSingletonClass W] [Fintype A] [Fintype B] [Fintype W]

def joint (Q : Measure X) (f : X→A) (g : X→B) (a : A) (b : B) : ℝ :=
  obsWeight Q (fun x=>(f x,g x)) (a,b)

omit [Fintype A] in
theorem actual_marginal_fst (Q : Measure X) [IsFiniteMeasure Q] (f : X→A) (g : X→B)
    (hf : Measurable f) (hg : Measurable g) (a : A) :
    marginal (joint Q f g) a=obsWeight Q f a := by
  let S (b : B) := (fun x=>(f x,g x)) ⁻¹' ({(a,b)} : Set (A×B))
  have hS (b : B) : MeasurableSet (S b) := (hf.prodMk hg) (measurableSet_singleton _)
  have hu : (⋃ b,S b)= f ⁻¹' {a} := by
    ext x
    simp [S]
  have hd : Pairwise (fun b c=>Disjoint (S b) (S c)) := by
    intro b c hbc
    refine Set.disjoint_left.mpr fun x hx hy=>hbc ?_
    have h1 : (f x,g x)=(a,b) := hx
    have h2 : (f x,g x)=(a,c) := hy
    exact congrArg Prod.snd (h1.symm.trans h2)
  change (∑ b,(Q (S b)).toReal)=(Q (f ⁻¹' {a})).toReal
  have hMass : Q (⋃ b,S b)=∑ b,Q (S b) := by
    rw [measure_iUnion hd hS,tsum_fintype]
  rw [←ENNReal.toReal_sum (fun b _=>measure_ne_top Q (S b)),←hMass,hu]

omit [Fintype B] in
theorem actual_marginal_snd (Q : Measure X) [IsFiniteMeasure Q] (f : X→A) (g : X→B)
    (hf : Measurable f) (hg : Measurable g) (b : B) :
    column (joint Q f g) b=obsWeight Q g b := by
  have he : (fun a=>joint Q f g a b)=(fun a=>joint Q g f b a) := by
    funext a
    exact congrArg (fun s : Set X=>(Q s).toReal) (by ext x; simp; tauto)
  unfold column
  rw [he]
  exact actual_marginal_fst Q g f hg hf b

omit [Fintype A] in
def fiberLaw (Q : Measure X) (f : X→A) (a : A) : Measure X :=
  (Q (f ⁻¹' {a}))⁻¹ • Q.restrict (f ⁻¹' {a})

omit [Fintype A] [Fintype B] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem fiberLaw_apply (Q : Measure X) (f : X→A) (g : X→B)
    (hg : Measurable g) (a : A) (b : B) :
    fiberLaw Q f a (g ⁻¹' {b})=(Q (f ⁻¹' {a}))⁻¹ * Q ((fun x=>(f x,g x)) ⁻¹' {(a,b)}) := by
  rw [fiberLaw,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply (hg (measurableSet_singleton _))]
  congr 2
  ext x
  simp; tauto

omit [Fintype A] in
theorem cond_eq_fiber_obsWeight (Q : Measure X) [IsFiniteMeasure Q] (f : X→A) (g : X→B)
    (hf : Measurable f) (hg : Measurable g) (a : A) (b : B) :
    cond (joint Q f g) a b=obsWeight (fiberLaw Q f a) g b := by
  rw [FiniteEntropyChain.cond,actual_marginal_fst Q f g hf hg]
  unfold joint obsWeight
  rw [fiberLaw_apply Q f g hg a b,ENNReal.toReal_mul,ENNReal.toReal_inv,div_eq_mul_inv,mul_comm]

theorem actual_conditional_entropy (Q : Measure X) [IsFiniteMeasure Q] (f : X→A) (g : X→B)
    (hf : Measurable f) (hg : Measurable g) :
    conditionalEntropy (joint Q f g)=
      ∑ a,obsWeight Q f a*obsEntropy (fiberLaw Q f a) g := by
  unfold conditionalEntropy obsEntropy
  apply Finset.sum_congr rfl
  intro a _
  rw [actual_marginal_fst Q f g hf hg]
  have e : FiniteEntropyChain.cond (joint Q f g) a=obsWeight (fiberLaw Q f a) g :=
    funext fun b=>cond_eq_fiber_obsWeight Q f g hf hg a b
  rw [e]

theorem actual_obs_entropy_three_labels_ae (Q : Measure X) [IsProbabilityMeasure Q]
    (w : X→W) (f : X→A) (g : X→B)
    (hw : Measurable w) (hf : Measurable f) (hg : Measurable g)
    (S : W→Finset A) (T : B→Finset A) {K J : ℕ}
    (hS : ∀ᵐ x ∂Q,f x∈S (w x)) (hT : ∀ᵐ x ∂Q,f x∈T (g x))
    (hK : ∀ a,(S a).card≤K) (hJ : ∀ b,(T b).card≤J) :
    obsEntropy Q g≥obsEntropy Q f+
      (∑ a,obsWeight Q w a*obsEntropy (fiberLaw Q w a) g)-Real.log K-Real.log J := by
  let j (u : W) (a : A) (b : B) := obsWeight Q (fun x=>(w x,(f x,g x))) (u,(a,b))
  have h1 : (fun u a=>marginal (j u) a)=joint Q w f := by
    funext u a
    let L := fun x=>(w x,f x)
    have h := actual_marginal_fst Q L g (hw.prodMk hf) hg (u,a)
    convert h using 1
    unfold marginal j joint obsWeight
    congr 1
    funext b
    congr 2
    ext x
    simp [L]; tauto
  have h2 : coarseFine j=joint Q f g := by
    funext a b
    let L := fun x=>(f x,g x)
    have h := actual_marginal_snd Q w L hw (hf.prodMk hg) (a,b)
    exact h
  have h3 : (fun u b=>column (j u) b)=joint Q w g := by
    funext u b
    let L := fun x=>(w x,g x)
    have h := actual_marginal_fst Q L f (hw.prodMk hg) hf (u,b)
    convert h using 1
    unfold column marginal j joint obsWeight
    congr 1
    funext a
    congr 2
    ext x
    simp [L]; tauto
  have h4 : (fun b a=>coarseFine j a b)=joint Q g f := by
    rw [h2]
    funext b a
    unfold joint obsWeight
    exact congrArg (fun s : Set X=>(Q s).toReal) (by ext x; simp; tauto)
  have hs0 (u : W) (a : A) (h : a∉S u) : marginal (j u) a=0 := by
    change (fun u a=>marginal (j u) a) u a=0
    rw [h1]
    have he : Q ((fun x=>(w x,f x)) ⁻¹' ({(u,a)} : Set (W×A)))=0 := by
      have hA : ∀ᵐ x ∂Q,x∉(fun x=>(w x,f x)) ⁻¹' ({(u,a)} : Set (W×A)) := by
        filter_upwards [hS] with x hxS hx
        have hx' : w x=u ∧ f x=a := Prod.mk.inj hx
        exact h (by simpa only [hx'.1,hx'.2] using hxS)
      simpa only [not_not] using ae_iff.mp hA
    simp [joint,obsWeight,he]
  have ht0 (b : B) (a : A) (h : a∉T b) : coarseFine j a b=0 := by
    rw [h2]
    have he : Q ((fun x=>(f x,g x)) ⁻¹' ({(a,b)} : Set (A×B)))=0 := by
      have hA : ∀ᵐ x ∂Q,x∉(fun x=>(f x,g x)) ⁻¹' ({(a,b)} : Set (A×B)) := by
        filter_upwards [hT] with x hxT hx
        have hx' : f x=a ∧ g x=b := Prod.mk.inj hx
        exact h (by simpa only [hx'.1,hx'.2] using hxT)
      simpa only [not_not] using ae_iff.mp hA
    simp [joint,obsWeight,he]
  have H := FiniteCoarseFineEntropy.finite_clock_entropy_with_lists j (fun _ _ _=>ENNReal.toReal_nonneg)
    (by rw [h1]; simp_rw [actual_marginal_fst Q w f hw hf]; exact obsWeight_sum Q w hw)
    (by rw [h4]; simp_rw [actual_marginal_fst Q g f hg hf]; exact obsWeight_sum Q g hg)
    S T hs0 ht0 hK hJ
  rw [h4,h3,h2,actual_conditional_entropy Q w g hw hg] at H
  have hF : marginal (joint Q f g)=obsWeight Q f := funext (actual_marginal_fst Q f g hf hg)
  have hG : marginal (joint Q g f)=obsWeight Q g := funext (actual_marginal_fst Q g f hg hf)
  rw [hF,hG] at H
  exact H

theorem actual_obs_entropy_three_labels (Q : Measure X) [IsProbabilityMeasure Q]
    (w : X→W) (f : X→A) (g : X→B)
    (hw : Measurable w) (hf : Measurable f) (hg : Measurable g)
    (S : W→Finset A) (T : B→Finset A) {K J : ℕ}
    (hS : ∀ x,f x∈S (w x)) (hT : ∀ x,f x∈T (g x))
    (hK : ∀ a,(S a).card≤K) (hJ : ∀ b,(T b).card≤J) :
    obsEntropy Q g≥obsEntropy Q f+
      (∑ a,obsWeight Q w a*obsEntropy (fiberLaw Q w a) g)-Real.log K-Real.log J :=
  actual_obs_entropy_three_labels_ae Q w f g hw hf hg S T (Eventually.of_forall hS)
    (Eventually.of_forall hT) hK hJ

end MultiplicativeConvolutions.ActualObservationChain
