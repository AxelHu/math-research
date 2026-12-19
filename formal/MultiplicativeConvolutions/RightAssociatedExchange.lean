import MultiplicativeConvolutions.MiddlePrefixExchange

/-! A deterministic middle exchange for a right-associated clock cut,
and an exact weighted summation over the middle words only. -/
noncomputable section
namespace MultiplicativeConvolutions.RightAssociatedExchange
open MeasureTheory Set
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.ConcatenatedStoppedLabels
open MultiplicativeConvolutions.ConcatenatedPrefixProduct
open MultiplicativeConvolutions.OriginalShiftedPrefixChannel
open MultiplicativeConvolutions.MiddlePrefixExchange
open scoped Classical BigOperators ENNReal

variable {I : Type*} {X : I→Type*}

def threeSplit (k l r : I→ℕ) :
    Prefix (fun i=>k i+(l i+r i)) X ≃ Prefix k X × (Prefix l X × Prefix r X) :=
  (prefixSplitEquiv k (fun i=>l i+r i)).trans
    ((Equiv.refl (Prefix k X)).prodCongr (prefixSplitEquiv l r))

theorem threeSplit_symm_apply (k l r : I→ℕ) (x : Prefix k X) (y : Prefix l X) (z : Prefix r X) :
    (threeSplit k l r).symm (x,y,z)=concatWord k (fun i=>l i+r i) x (concatWord l r y z) := rfl

def rightMiddlePermutation (k l r : I→ℕ) (f : Equiv.Perm (Prefix l X)) :
    Equiv.Perm (Prefix (fun i=>k i+(l i+r i)) X) :=
  let E := threeSplit (X:=X) k l r
  (E.trans ((Equiv.refl _).prodCongr (f.prodCongr (Equiv.refl _)))).trans E.symm

theorem rightMiddlePermutation_symm_apply (k l r : I→ℕ) (f : Equiv.Perm (Prefix l X))
    (x : Prefix k X) (y : Prefix l X) (z : Prefix r X) :
    rightMiddlePermutation k l r f ((threeSplit k l r).symm (x,y,z))=
      (threeSplit k l r).symm (x,f y,z) := by
  unfold rightMiddlePermutation
  simp

variable [Fintype I] {m : I→ℕ} {V : I→Type*}
  [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]
  (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)] (g : ∀ i,Fin (m i)→V i)

theorem three_stoppedPrefixWeight (k l r : I→ℕ) (cal : Flat V)
    (x : Prefix k (fun i=>Fin (m i))) (y : Prefix l (fun i=>Fin (m i)))
    (z : Prefix r (fun i=>Fin (m i))) :
    stoppedPrefixWeight μ g (fun i=>k i+(l i+r i)) cal ((threeSplit k l r).symm (x,y,z))=
      stoppedPrefixWeight μ g k cal x*
        (stoppedPrefixWeight μ g l (rest k cal) y*stoppedPrefixWeight μ g r (rest l (rest k cal)) z) := by
  rw [threeSplit_symm_apply,stoppedPrefixWeight_concat,stoppedPrefixWeight_concat]

theorem rightMiddlePermutation_preserves (k l r : I→ℕ) (cal : Flat V)
    (f : Equiv.Perm (Prefix l (fun i=>Fin (m i))))
    (hf : ∀ w,stoppedPrefixWeight μ g l (rest k cal) (f w)=stoppedPrefixWeight μ g l (rest k cal) w)
    (w : Prefix (fun i=>k i+(l i+r i)) (fun i=>Fin (m i))) :
    stoppedPrefixWeight μ g (fun i=>k i+(l i+r i)) cal (rightMiddlePermutation k l r f w)=
      stoppedPrefixWeight μ g (fun i=>k i+(l i+r i)) cal w := by
  obtain ⟨⟨x,y,z⟩,rfl⟩ := (threeSplit k l r).symm.surjective w
  rw [rightMiddlePermutation_symm_apply,three_stoppedPrefixWeight,three_stoppedPrefixWeight,hf]

omit [Fintype I] in
theorem stoppedPrefixWeight_nonneg (k : I→ℕ) (cal : Flat V) (x : Prefix k (fun i=>Fin (m i))) :
    0≤stoppedPrefixWeight μ g k cal x := ENNReal.toReal_nonneg

theorem stoppedPrefixWeight_sum (k : I→ℕ) (cal : Flat V) :
    ∑ w,stoppedPrefixWeight μ g k cal w=1 := by
  unfold stoppedPrefixWeight
  rw [←ENNReal.toReal_sum (fun _ _=>measure_ne_top _ _),sum_measure_singleton,
    Finset.coe_univ,measure_univ,ENNReal.toReal_one]

theorem productWeighted_middle (k l r : I→ℕ) (cal : Flat V)
    (F : Prefix l (fun i=>Fin (m i))→ℝ) :
    (∑ w,stoppedPrefixWeight μ g (fun i=>k i+(l i+r i)) cal w * F ((threeSplit k l r w).2.1))=
      ∑ y,stoppedPrefixWeight μ g l (rest k cal) y * F y := by
  rw [←(threeSplit (X:=fun i=>Fin (m i)) k l r).symm.sum_comp]
  simp only [Equiv.apply_symm_apply,Fintype.sum_prod_type]
  simp_rw [three_stoppedPrefixWeight]
  have h (x : Prefix k (fun i=>Fin (m i))) (y : Prefix l (fun i=>Fin (m i))) :
      (∑ z,stoppedPrefixWeight μ g k cal x*
        (stoppedPrefixWeight μ g l (rest k cal) y*stoppedPrefixWeight μ g r (rest l (rest k cal)) z)*F y)=
      stoppedPrefixWeight μ g k cal x*(stoppedPrefixWeight μ g l (rest k cal) y*F y) := by
    calc
      _ = (∑ z, (stoppedPrefixWeight μ g k cal x*(stoppedPrefixWeight μ g l (rest k cal) y*F y))*
        stoppedPrefixWeight μ g r (rest l (rest k cal)) z) := by
          apply Finset.sum_congr rfl
          intro z _
          ring
      _ = _ := by rw [←Finset.mul_sum,stoppedPrefixWeight_sum,mul_one]
  simp_rw [h,←Finset.mul_sum,←Finset.sum_mul,stoppedPrefixWeight_sum,one_mul]

variable {A : Type*} [Fintype A]

theorem permCoupling_score (p : A→ℝ) (f : Equiv.Perm A) (G : A→A→Prop) :
    (∑ xy∈Finset.univ.filter (fun xy : A×A=>G xy.1 xy.2),permCoupling p f xy.1 xy.2) =
      ∑ x,if G x (f x) then p x else 0 := by
  rw [Finset.sum_filter,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (f x)]
  · simp [permCoupling]
  · intro y _ hy
    simp [permCoupling,hy]
  · simp

end MultiplicativeConvolutions.RightAssociatedExchange
