import MultiplicativeConvolutions.ConcatenatedStoppedLabels
import MultiplicativeConvolutions.OriginalShiftedPrefixChannel
import Mathlib.Algebra.BigOperators.Fin

/-! Split the actual dependent stopped word at a calendar-determined
cut; the probability of a specified concatenation is the exact product
of the probability of the two blocks. -/
noncomputable section
namespace MultiplicativeConvolutions.ConcatenatedPrefixProduct
open MeasureTheory Set
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.ConcatenatedStoppedLabels
open MultiplicativeConvolutions.FiniteCalendarFiberKernel
open MultiplicativeConvolutions.OriginalShiftedPrefixChannel
open scoped Classical BigOperators ENNReal

variable {I : Type*} {X : I→Type*}

def concatWord (k l : I→ℕ) (a : Prefix k X) (b : Prefix l X) :
    Prefix (fun i=>k i+l i) X := fun p=>
  Fin.addCases (fun i=>a ⟨p.1,i⟩) (fun i=>b ⟨p.1,i⟩) p.2

theorem split_concat_word (k l : I→ℕ) (a : Prefix k X) (b : Prefix l X) :
    splitWord k l (concatWord k l a b)=(a,b) := by
  apply Prod.ext
  · funext p
    change Fin.addCases (motive:=fun _=>X p.1) (fun i=>a ⟨p.1,i⟩) (fun i=>b ⟨p.1,i⟩) (Fin.castAdd (l p.1) p.2)=_
    simp
  · funext p
    change Fin.addCases (motive:=fun _=>X p.1) (fun i=>a ⟨p.1,i⟩) (fun i=>b ⟨p.1,i⟩) (Fin.natAdd (k p.1) p.2)=_
    simp

def prefixSplitEquiv (k l : I→ℕ) : Prefix (fun i=>k i+l i) X≃Prefix k X×Prefix l X where
  toFun := splitWord k l
  invFun p := concatWord k l p.1 p.2
  left_inv w := splitWord_injective k l (split_concat_word k l (splitWord k l w).1 (splitWord k l w).2)
  right_inv w := split_concat_word k l w.1 w.2

variable [Fintype I] {m : I→ℕ} {V : I→Type*}
  [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]
  [∀ i,NeZero (m i)] (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)]
  (g : ∀ i,Fin (m i)→V i)

omit [∀ i,NeZero (m i)] in
theorem stoppedPrefixWeight_product_atoms (k : I→ℕ) (cal : Flat V) (w : Prefix k (fun i=>Fin (m i))) :
    stoppedPrefixWeight μ g k cal w=
      ∏ p : Σ i,Fin (k i), (atomKernel (μ p.1) (g p.1) (cal (p.1,p.2.val)) {w p}).toReal := by
  unfold stoppedPrefixWeight
  rw [Measure.infinitePi_eq_pi,Measure.pi_singleton,ENNReal.toReal_prod]

set_option maxHeartbeats 900000 in
omit [∀ i,NeZero (m i)] in
theorem stoppedPrefixWeight_concat (k l : I→ℕ) (cal : Flat V)
    (a : Prefix k (fun i=>Fin (m i))) (b : Prefix l (fun i=>Fin (m i))) :
    stoppedPrefixWeight μ g (fun i=>k i+l i) cal (concatWord k l a b)=
      stoppedPrefixWeight μ g k cal a*stoppedPrefixWeight μ g l (rest k cal) b := by
  rw [stoppedPrefixWeight_product_atoms,stoppedPrefixWeight_product_atoms,
    stoppedPrefixWeight_product_atoms,Fintype.prod_sigma,Fintype.prod_sigma,Fintype.prod_sigma,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fin.prod_univ_add]
  congr 1
  · apply Finset.prod_congr rfl
    intro p _
    have h : concatWord k l a b ⟨i,Fin.castAdd (l i) p⟩=a ⟨i,p⟩ := by
      change Fin.addCases (motive:=fun _=>Fin (m i)) (fun n=>a ⟨i,n⟩) (fun n=>b ⟨i,n⟩) (Fin.castAdd (l i) p)=_
      simp
    simp only [h,Fin.val_castAdd]
  · apply Finset.prod_congr rfl
    intro p _
    have h : concatWord k l a b ⟨i,Fin.natAdd (k i) p⟩=b ⟨i,p⟩ := by
      change Fin.addCases (motive:=fun _=>Fin (m i)) (fun n=>a ⟨i,n⟩) (fun n=>b ⟨i,n⟩) (Fin.natAdd (k i) p)=_
      simp
    simp only [h,Fin.val_natAdd,rest]

end MultiplicativeConvolutions.ConcatenatedPrefixProduct
