import MultiplicativeConvolutions.FiniteMaximumAgreement
import MultiplicativeConvolutions.FiniteGridObservationEntropy
import MultiplicativeConvolutions.FiniteCalendarFiberKernel

/-! Lift a finite-label coupling back to the original observational
laws, by taking products of the normalized label restrictions. -/
noncomputable section
namespace MultiplicativeConvolutions.LiftFiniteObservedCoupling

open Set Filter MeasureTheory ProbabilityTheory
open MultiplicativeConvolutions.FiniteMaximumAgreement
open MultiplicativeConvolutions.FiniteGridObservationEntropy
open MultiplicativeConvolutions.FiniteCalendarFiberKernel
open scoped Classical ENNReal BigOperators

variable {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
  (P : Measure X) (Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  (f : X→A) (g : Y→A)

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem atomConditional_mul_mass (s : Set X) (hs : MeasurableSet s) (a : A) :
    P (f ⁻¹' {a})*atomConditional P f a s=P (s∩f ⁻¹' {a}) := by
  have he : atomFiber f a=f ⁻¹' {a} := rfl
  by_cases h : P (f ⁻¹' {a})=0
  · suffices P (s∩f ⁻¹' {a})=0 by rw [h,zero_mul,this]
    exact le_antisymm ((measure_mono Set.inter_subset_right).trans h.le) (zero_le _)
  · rw [atomConditional,he,if_neg h,Measure.smul_apply,smul_eq_mul,←mul_assoc,
      ENNReal.mul_inv_cancel h (measure_ne_top P _),one_mul,Measure.restrict_apply hs]

theorem sum_label_restrictions (hf : Measurable f) (s : Set X) (hs : MeasurableSet s) :
    (∑ a,P (f ⁻¹' {a})*atomConditional P f a s)=P s := by
  simp_rw [atomConditional_mul_mass P f s hs]
  let E (a : A) := s∩f ⁻¹' {a}
  have hE : (⋃ a,E a)=s := by
    ext x
    simp only [mem_iUnion,mem_inter_iff,mem_preimage,mem_singleton_iff,E]
    exact ⟨fun ⟨_,hx,_⟩=>hx,fun hx=>⟨f x,hx,rfl⟩⟩
  have hD : Pairwise (fun a b=>Disjoint (E a) (E b)) := by
    intro a b hab
    apply Set.disjoint_left.mpr
    intro x ha hb
    exact hab (ha.2.symm.trans hb.2)
  change (∑ a,P (E a))=P s
  calc
    _ = ∑' a : A,P (E a) := (tsum_fintype (fun a : A=>P (E a))).symm
    _ = P (⋃ a,E a) := (measure_iUnion hD (fun a=>hs.inter (hf (measurableSet_singleton a)))).symm
    _ = P s := congrArg P hE

def liftedCoupling (w : A→A→ℝ) : Measure (X×Y) :=
  ∑ a : A×A, ENNReal.ofReal (w a.1 a.2) • (atomConditional P f a.1).prod (atomConditional Q g a.2)

omit [MeasurableSpace A] [MeasurableSingletonClass A] [IsProbabilityMeasure P] in
theorem liftedCoupling_rect (w : A→A→ℝ) (s : Set X) (t : Set Y) :
    liftedCoupling P Q f g w (s×ˢt)=
      ∑ a,∑ b,ENNReal.ofReal (w a b)*(atomConditional P f a s*atomConditional Q g b t) := by
  unfold liftedCoupling
  rw [Measure.finset_sum_apply,Fintype.sum_prod_type]
  simp_rw [Measure.smul_apply,smul_eq_mul,Measure.prod_prod]

theorem liftedCoupling_fst (w : A→A→ℝ) (hw : ∀ a b,0≤w a b) (hf : Measurable f)
    (hL : ∀ a,(∑ b,w a b)=obsWeight P f a) :
    (liftedCoupling P Q f g w).map Prod.fst=P := by
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply measurable_fst hs]
  rw [show (Prod.fst : X×Y→X) ⁻¹' s=s×ˢuniv by
    ext z
    simp]
  rw [liftedCoupling_rect]
  simp only [measure_univ,mul_one,←Finset.sum_mul,←ENNReal.ofReal_sum_of_nonneg (fun b _=>hw _ b),hL,obsWeight,
    ENNReal.ofReal_toReal (measure_ne_top P _)]
  exact sum_label_restrictions P f hf s hs

theorem liftedCoupling_snd (w : A→A→ℝ) (hw : ∀ a b,0≤w a b) (hg : Measurable g)
    (hR : ∀ b,(∑ a,w a b)=obsWeight Q g b) :
    (liftedCoupling P Q f g w).map Prod.snd=Q := by
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply measurable_snd hs]
  rw [show (Prod.snd : X×Y→Y) ⁻¹' s=univ×ˢs by
    ext z
    simp]
  rw [liftedCoupling_rect,Finset.sum_comm]
  simp only [measure_univ,one_mul,←Finset.sum_mul,←ENNReal.ofReal_sum_of_nonneg (fun a _=>hw a _),hR,obsWeight,
    ENNReal.ofReal_toReal (measure_ne_top Q _)]
  exact sum_label_restrictions Q g hg s hs

omit [Fintype A] [IsProbabilityMeasure P] in
theorem atomConditional_fiber_ae (hf : Measurable f) (a : A) (h : P (f ⁻¹' {a})≠0) :
    ∀ᵐ x ∂atomConditional P f a,f x=a := by
  unfold atomConditional atomFiber
  rw [if_neg h]
  exact Measure.ae_smul_measure ((ae_restrict_iff' (hf (measurableSet_singleton a))).mpr
    (Eventually.of_forall fun _ hx=>hx)) _

omit [Fintype A] in
theorem atomProduct_label_agreement {a : A} (hf : Measurable f) (hg : Measurable g)
    (ha : P (f ⁻¹' {a})≠0) (hb : Q (g ⁻¹' {a})≠0) :
    ((atomConditional P f a).prod (atomConditional Q g a))
      {z : X×Y | f z.1≠g z.2}=0 := by
  let P₀ := atomConditional P f a
  let Q₀ := atomConditional Q g a
  have h₁ : MeasurePreserving (Prod.fst : X×Y→X) (P₀.prod Q₀) P₀ := by
    refine ⟨measurable_fst,?_⟩
    rw [Measure.map_fst_prod,measure_univ,one_smul]
  have h₂ : MeasurePreserving (Prod.snd : X×Y→Y) (P₀.prod Q₀) Q₀ := by
    refine ⟨measurable_snd,?_⟩
    rw [Measure.map_snd_prod,measure_univ,one_smul]
  have hL := h₁.quasiMeasurePreserving.ae (atomConditional_fiber_ae P f hf a ha)
  have hR := h₂.quasiMeasurePreserving.ae (atomConditional_fiber_ae Q g hg a hb)
  apply ae_iff.mp
  filter_upwards [hL,hR] with z hz₁ hz₂
  exact hz₁.trans hz₂.symm

theorem liftedCoupling_mismatch_le (w : A→A→ℝ) (hw : ∀ a b,0≤w a b)
    (hf : Measurable f) (hg : Measurable g)
    (hP : ∀ a,(∑ b,w a b)=obsWeight P f a) (hQ : ∀ b,(∑ a,w a b)=obsWeight Q g b) :
    liftedCoupling P Q f g w {z | f z.1≠g z.2}≤
      ENNReal.ofReal (∑ a,∑ b,if a≠b then w a b else 0) := by
  let E : Set (X×Y) := {z | f z.1≠g z.2}
  change liftedCoupling P Q f g w E≤_
  unfold liftedCoupling
  rw [Measure.finset_sum_apply,Fintype.sum_prod_type,
    ENNReal.ofReal_sum_of_nonneg (fun a _=>Finset.sum_nonneg fun b _=>by
      split; exact hw a b; exact le_rfl)]
  apply Finset.sum_le_sum
  intro a _
  rw [ENNReal.ofReal_sum_of_nonneg (fun b _=>by split; exact hw a b; exact le_rfl)]
  apply Finset.sum_le_sum
  intro b _
  rw [Measure.smul_apply,smul_eq_mul]
  by_cases h : a=b
  · subst b
    rw [if_neg (not_ne_iff.mpr rfl),ENNReal.ofReal_zero]
    by_cases hL : P (f ⁻¹' {a})=0
    · have h₀ : w a a≤obsWeight P f a := by rw [←hP]; exact Finset.single_le_sum (fun b _=>hw a b) (Finset.mem_univ a)
      have hZ : w a a=0 := le_antisymm (by simpa [obsWeight,hL] using h₀) (hw a a)
      simp [hZ]
    by_cases hR : Q (g ⁻¹' {a})=0
    · have h₀ : w a a≤obsWeight Q g a := by rw [←hQ]; exact Finset.single_le_sum (fun b _=>hw b a) (Finset.mem_univ a)
      have hZ : w a a=0 := le_antisymm (by simpa [obsWeight,hR] using h₀) (hw a a)
      simp [hZ]
    have hE : ((atomConditional P f a).prod (atomConditional Q g a)) E=0 :=
      atomProduct_label_agreement P Q f g hf hg hL hR
    simp [hE]
  · let S := (atomConditional P f a).prod (atomConditional Q g b)
    have hE : S E≤1 := (measure_mono (Set.subset_univ E)).trans_eq measure_univ
    rw [if_pos h]
    exact mul_le_of_le_one_right' hE

theorem lift_maximal_label_match (hf : Measurable f) (hg : Measurable g) :
    ∃ R : Measure (X×Y),R.map Prod.fst=P ∧ R.map Prod.snd=Q ∧
      R {z | f z.1≠g z.2}≤
        ENNReal.ofReal (remainderMass (obsWeight P f) (obsWeight Q g)) := by
  let p := obsWeight P f
  let q := obsWeight Q g
  let w := matchingCoupling p q
  have hp : ∀ a,0≤p a := fun _=>ENNReal.toReal_nonneg
  have hq : ∀ a,0≤q a := fun _=>ENNReal.toReal_nonneg
  have hp₁ : ∑ a,p a=1 := obsWeight_sum P f hf
  have hq₁ : ∑ a,q a=1 := obsWeight_sum Q g hg
  have hw : ∀ a b,0≤w a b := matchingCoupling_nonneg p q hp hq
  have hP : ∀ a,(∑ b,w a b)=p a := matchingCoupling_left p q hp₁ hq₁
  have hQ : ∀ b,(∑ a,w a b)=q b := matchingCoupling_right p q hp₁ hq₁
  refine ⟨liftedCoupling P Q f g w,liftedCoupling_fst P Q f g w hw hf hP,liftedCoupling_snd P Q f g w hw hg hQ,?_⟩
  have h := liftedCoupling_mismatch_le P Q f g w hw hf hg hP hQ
  rw [matchingCoupling_mismatch p q hp₁ hq₁] at h
  exact h

end MultiplicativeConvolutions.LiftFiniteObservedCoupling
