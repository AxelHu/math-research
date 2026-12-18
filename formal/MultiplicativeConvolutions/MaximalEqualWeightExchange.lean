import MultiplicativeConvolutions.Exchange
import Mathlib.Data.Finset.Max

/-! Maximize the number of moved vertices among admissible finite
involutions. The moved endpoints cover every equal-weight edge. -/
noncomputable section
namespace MultiplicativeConvolutions.MaximalEqualWeightExchange

open scoped Classical BigOperators

variable {A : Type*} [Fintype A]

def moved (f : A→A) : Finset A := Finset.univ.filter fun a=>f a≠a

def eligibleSwap (w : A→ℝ) (E : A→A→Prop) (f : A→A) : Prop :=
  Function.Involutive f ∧ (∀ x,w (f x)=w x) ∧ ∀ x,f x≠x→E x (f x)

omit [Fintype A] in
theorem add_unmatched_swap (w : A→ℝ) (E : A→A→Prop) (hSym : Symmetric E)
    (f : A→A) (hF : eligibleSwap w E f) {a b : A}
    (_hab : a≠b) (hA : f a=a) (hB : f b=b) (he : E a b) (hw : w a=w b) :
    eligibleSwap w E (fun x=>Equiv.swap a b (f x)) := by
  let g (x : A) := Equiv.swap a b (f x)
  have hgA : g a=b := by simp [g,hA]
  have hgB : g b=a := by simp [g,hB]
  have hgF (x : A) (ha : x≠a) (hb : x≠b) : g x=f x := by
    have hfa : f x≠a := fun h=>ha (hF.1.injective (h.trans hA.symm))
    have hfb : f x≠b := fun h=>hb (hF.1.injective (h.trans hB.symm))
    simp [g,Equiv.swap_apply_def,hfa,hfb]
  change eligibleSwap w E g
  refine ⟨?_,?_,?_⟩
  · intro x
    by_cases hxa : x=a
    · rw [hxa,hgA,hgB]
    by_cases hxb : x=b
    · rw [hxb,hgB,hgA]
    rw [hgF x hxa hxb,hgF (f x) (fun h=>hxa (hF.1.injective (h.trans hA.symm)))
      (fun h=>hxb (hF.1.injective (h.trans hB.symm))),hF.1 x]
  · intro x
    by_cases hxa : x=a
    · rw [hxa,hgA,hw]
    by_cases hxb : x=b
    · rw [hxb,hgB,hw]
    rw [hgF x hxa hxb,hF.2.1 x]
  · intro x hx
    by_cases hxa : x=a
    · rwa [hxa,hgA]
    by_cases hxb : x=b
    · rw [hxb,hgB]
      exact hSym he
    rw [hgF x hxa hxb] at hx ⊢
    exact hF.2.2 x hx

theorem exists_covering_equal_weight_swap (w : A→ℝ) (E : A→A→Prop) (hSym : Symmetric E) :
    ∃ f : A→A, eligibleSwap w E f ∧ ∀ a b,a≠b→E a b→w a=w b→f a≠a∨f b≠b := by
  let S := Finset.univ.filter (eligibleSwap w E)
  have hS : S.Nonempty := by
    refine ⟨id,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    exact ⟨fun _=>rfl,fun _=>rfl,fun x h=>False.elim (h rfl)⟩
  obtain ⟨f,hf,hMax⟩ := Finset.exists_max_image S (fun f=>(moved f).card) hS
  have hF : eligibleSwap w E f := (Finset.mem_filter.mp hf).2
  refine ⟨f,hF,?_⟩
  intro a b hab hE hw
  by_contra! h
  let g (x : A) := Equiv.swap a b (f x)
  have hG : eligibleSwap w E g :=
    add_unmatched_swap w E hSym f hF hab h.1 h.2 hE hw
  have hAg : g a=b := by simp [g,h.1]
  have hInc : moved f⊆moved g := by
    intro x hx
    have hx' := (Finset.mem_filter.mp hx).2
    have hxa : x≠a := fun e=>hx' (e ▸ h.1)
    have hxb : x≠b := fun e=>hx' (e ▸ h.2)
    have ha : f x≠a := fun e=>hxa (hF.1.injective (e.trans h.1.symm))
    have hb : f x≠b := fun e=>hxb (hF.1.injective (e.trans h.2.symm))
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [g,Equiv.swap_apply_def,ha,hb] using hx'⟩
  have hLess : moved f⊂moved g := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hInc,?_⟩
    intro he
    have ha : a∈moved g := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [hAg]; exact hab.symm⟩
    rw [←he] at ha
    exact (Finset.mem_filter.mp ha).2 h.1
  have hMax' := hMax g (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hG⟩)
  exact not_lt_of_ge hMax' (Finset.card_lt_card hLess)

end MultiplicativeConvolutions.MaximalEqualWeightExchange
