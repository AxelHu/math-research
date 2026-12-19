import MultiplicativeConvolutions.ClockSignedCountApproximation

/-! Integer finite-alphabet counts plus diagonal translation are dense
in the closed signed clock group of the paper. -/
noncomputable section
namespace MultiplicativeConvolutions.AlgebraicSignedClockGroup

open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.SignedClockGroup
open MultiplicativeConvolutions.ClockSignedCountApproximation
open scoped Classical BigOperators
variable {I : Type*} [Fintype I] {n : I→ℕ}

abbrev IntegerCounts (n : I→ℕ) := ∀ i,Fin (n i)→ℤ

omit [Fintype I] in
theorem countVector_zero (s : ∀ i,Fin (n i)→ℝ) : countVector s (0:IntegerCounts n)=0 := by
  funext i
  simp [countVector]

omit [Fintype I] in
theorem countVector_add (s : ∀ i,Fin (n i)→ℝ) (z z' : IntegerCounts n) :
    countVector s (z+z')=countVector s z+countVector s z' := by
  funext i
  simp only [countVector,Pi.add_apply,Int.cast_add,add_mul,Finset.sum_add_distrib,Prod.mk_add_mk]

omit [Fintype I] in
theorem countVector_neg (s : ∀ i,Fin (n i)→ℝ) (z : IntegerCounts n) :
    countVector s (-z)=-countVector s z := by
  funext i
  simp only [countVector,Pi.neg_apply,Int.cast_neg,neg_mul,Finset.sum_neg_distrib,Prod.neg_mk]

omit [Fintype I] in
theorem countVector_increment (s : ∀ i,Fin (n i)→ℝ) (b : Σ i,Fin (n i)) :
    countVector s (Pi.single b.1 (Pi.single b.2 1))=increment s b := by
  obtain ⟨i,j⟩ := b
  funext k
  by_cases h : k=i
  · subst k
    simp only [countVector,increment,Pi.single_eq_same]
    have hR : (∑ a,(((Pi.single (M:=fun _=>ℤ) j (1:ℤ)) a : ℤ):ℝ)*clockDuration (s i) a)=clockDuration (s i) j := by
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
      · simp
      · intro a _ ha
        simp [Pi.single_eq_of_ne ha]
    have hS : (∑ a,(((Pi.single (M:=fun _=>ℤ) j (1:ℤ)) a : ℤ):ZMod 2)*signBit (s i a))=signBit (s i j) := by
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
      · simp
      · intro a _ ha
        simp [Pi.single_eq_of_ne ha]
    exact Prod.ext hR hS
  · simp [countVector,increment,Pi.single_eq_of_ne h]

def algebraicGroup (s : ∀ i,Fin (n i)→ℝ) : AddSubgroup (ClockGroup I) where
  carrier := {v | ∃ t : ℝ, ∃ z : IntegerCounts n, v=diagonal t+countVector s z}
  zero_mem' := ⟨0,0,by rw [countVector_zero,add_zero]; rfl⟩
  add_mem' := by
    rintro _ _ ⟨t,z,rfl⟩ ⟨t',z',rfl⟩
    refine ⟨t+t',z+z',?_⟩
    have ht : diagonal (I:=I) (t+t')=diagonal t+diagonal t' := by
      funext i
      exact Prod.ext rfl (zero_add (0:ZMod 2)).symm
    rw [ht,countVector_add]
    abel
  neg_mem' := by
    rintro _ ⟨t,z,rfl⟩
    refine ⟨-t,-z,?_⟩
    have ht : diagonal (I:=I) (-t)=-diagonal t := by
      funext i
      simp [diagonal]
    rw [ht,countVector_neg]
    abel

omit [Fintype I] in
theorem clockGroup_le_algebraic_closure (s : ∀ i,Fin (n i)→ℝ) :
    clockGroup s≤(algebraicGroup s).topologicalClosure := by
  unfold clockGroup
  apply AddSubgroup.topologicalClosure_mono
  apply (AddSubgroup.closure_le (algebraicGroup s)).mpr
  rintro _ (⟨t,rfl⟩ | ⟨b,rfl⟩)
  · exact ⟨t,0,by simp [countVector_zero]⟩
  · exact ⟨0,Pi.single b.1 (Pi.single b.2 1),by
      rw [countVector_increment,show diagonal (I:=I) 0=0 from rfl,zero_add]⟩

end MultiplicativeConvolutions.AlgebraicSignedClockGroup
