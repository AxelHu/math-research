import MultiplicativeConvolutions.ConcatenatedPrefixProduct
import MultiplicativeConvolutions.Exchange

/-! A probability-preserving middle-word permutation lifts to a
probability-preserving permutation of the whole stopped word. -/
noncomputable section
namespace MultiplicativeConvolutions.MiddlePrefixExchange
open MeasureTheory Set
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.ConcatenatedStoppedLabels
open MultiplicativeConvolutions.ConcatenatedPrefixProduct
open MultiplicativeConvolutions.OriginalShiftedPrefixChannel
open scoped Classical BigOperators ENNReal

variable {I : Type*} {X : I→Type*}

def middlePermutation (k l n : I→ℕ) (f : Equiv.Perm (Prefix l X)) :
    Equiv.Perm (Prefix (fun i=>(k i+l i)+n i) X) :=
  let E := prefixSplitEquiv (X:=X) (fun i=>k i+l i) n
  let e := prefixSplitEquiv (X:=X) k l
  let g := (e.trans ((Equiv.refl (Prefix k X)).prodCongr f)).trans e.symm
  (E.trans (g.prodCongr (Equiv.refl (Prefix n X)))).trans E.symm

theorem middlePermutation_apply_concat (k l n : I→ℕ) (f : Equiv.Perm (Prefix l X))
    (a : Prefix k X) (b : Prefix l X) (c : Prefix n X) :
    middlePermutation k l n f (concatWord (fun i=>k i+l i) n (concatWord k l a b) c)=
      concatWord (fun i=>k i+l i) n (concatWord k l a (f b)) c := by
  let w := concatWord (fun i=>k i+l i) n (concatWord k l a b) c
  let u := splitWord (fun i=>k i+l i) n w
  let v := splitWord k l u.1
  change concatWord (fun i=>k i+l i) n (concatWord k l v.1 (f v.2)) u.2=_
  unfold v u w
  simp only [split_concat_word]

variable [Fintype I] {m : I→ℕ} {V : I→Type*}
  [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]
  (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)] (g : ∀ i,Fin (m i)→V i)

theorem middlePermutation_preserves_weight (k l n : I→ℕ) (cal : Flat V)
    (f : Equiv.Perm (Prefix l (fun i=>Fin (m i))))
    (hf : ∀ w,stoppedPrefixWeight μ g l (rest k cal) (f w)=stoppedPrefixWeight μ g l (rest k cal) w)
    (w : Prefix (fun i=>(k i+l i)+n i) (fun i=>Fin (m i))) :
    stoppedPrefixWeight μ g (fun i=>(k i+l i)+n i) cal (middlePermutation k l n f w)=
      stoppedPrefixWeight μ g (fun i=>(k i+l i)+n i) cal w := by
  let E := prefixSplitEquiv (X:=fun i=>Fin (m i)) (fun i=>k i+l i) n
  let e := prefixSplitEquiv (X:=fun i=>Fin (m i)) k l
  let a := (e (E w).1).1
  let b := (e (E w).1).2
  let c := (E w).2
  have hAB : concatWord k l a b=(E w).1 := by
    change e.symm (e (E w).1)=(E w).1
    exact e.symm_apply_apply _
  have hW : concatWord (fun i=>k i+l i) n (concatWord k l a b) c=w := by
    rw [hAB]
    change E.symm (E w)=w
    exact E.symm_apply_apply _
  rw [←hW,middlePermutation_apply_concat]
  simp only [stoppedPrefixWeight_concat,hf]

variable {A : Type*} [Fintype A]

def permCoupling (p : A→ℝ) (f : Equiv.Perm A) (x y : A) : ℝ := if y=f x then p x else 0

theorem permCoupling_row (p : A→ℝ) (f : Equiv.Perm A) (x : A) :
    ∑ y,permCoupling p f x y=p x := by
  unfold permCoupling
  rw [Finset.sum_eq_single (f x)]
  · simp
  · intro y _ h
    simp [h]
  · simp

theorem permCoupling_column (p : A→ℝ) (f : Equiv.Perm A) (hp : ∀ x,p (f x)=p x) (y : A) :
    ∑ x,permCoupling p f x y=p y := by
  unfold permCoupling
  rw [Finset.sum_eq_single (f.symm y)]
  · rw [Equiv.apply_symm_apply,if_pos rfl, ←hp (f.symm y),Equiv.apply_symm_apply]
  · intro x _ hx
    exact if_neg fun h=>hx (f.injective (h.symm.trans (f.apply_symm_apply y).symm))
  · simp

end MultiplicativeConvolutions.MiddlePrefixExchange
