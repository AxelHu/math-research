import MultiplicativeConvolutions.MaximalEqualWeightExchange
import Mathlib.MeasureTheory.Constructions.Pi

/-! A maximal matching can be chosen from the finite Boolean graph,
so choosing it independently of shifts is measurable. -/
noncomputable section
namespace MultiplicativeConvolutions.MeasurableMaximalExchange
open MeasureTheory Set
open MultiplicativeConvolutions.MaximalEqualWeightExchange
open scoped Classical BigOperators

variable {A : Type*} [Fintype A]

def symmetricGraph (G : A→A→Bool) (a b : A) : Prop := G a b=true ∧ G b a=true

omit [Fintype A] in
theorem symmetricGraph_symm (G : A→A→Bool) : Symmetric (symmetricGraph G) := fun _ _ h=>⟨h.2,h.1⟩

def graphExchange (G : A→A→Bool) : A→A :=
  Classical.choose (exists_covering_equal_weight_swap (fun _ : A=>(1:ℝ)) (symmetricGraph G) (symmetricGraph_symm G))

theorem graphExchange_involution (G : A→A→Bool) : Function.Involutive (graphExchange G) :=
  (Classical.choose_spec (exists_covering_equal_weight_swap
    (fun _ : A=>(1:ℝ)) (symmetricGraph G) (symmetricGraph_symm G))).1.1

theorem graphExchange_edge (G : A→A→Bool) (a : A) (h : graphExchange G a≠a) :
    G a (graphExchange G a)=true :=
  ((Classical.choose_spec (exists_covering_equal_weight_swap
    (fun _ : A=>(1:ℝ)) (symmetricGraph G) (symmetricGraph_symm G))).1.2.2 a h).1

theorem graphExchange_edge_cover (G : A→A→Bool) (hSym : ∀ a b,G a b=G b a)
    (a b : A) (hab : a≠b) (hG : G a b=true) :
    graphExchange G a≠a ∨ graphExchange G b≠b :=
  (Classical.choose_spec (exists_covering_equal_weight_swap
    (fun _ : A=>(1:ℝ)) (symmetricGraph G) (symmetricGraph_symm G))).2
      a b hab ⟨hG,(hSym b a).trans hG⟩ rfl

theorem graphExchange_preserves_actual_weight (G : A→A→Bool) (p : A→ℝ)
    (hP : ∀ a b,G a b=true→p a=p b) (a : A) :
    p (graphExchange G a)=p a := by
  by_cases h : graphExchange G a=a
  · rw [h]
  · exact (hP a _ (graphExchange_edge G a h)).symm

variable {X : Type*} [MeasurableSpace X] [MeasurableSpace A] [MeasurableSingletonClass A]

omit [MeasurableSingletonClass A] in
theorem measurable_graphExchange_apply (G : X→A→A→Bool)
    (hG : ∀ a b,Measurable (fun x=>G x a b)) (a : A) :
    Measurable (fun x=>graphExchange (G x) a) := by
  have h₁ : Measurable G := measurable_pi_lambda _ fun u=>measurable_pi_lambda _ fun v=>hG u v
  have h₂ : Measurable (fun H : A→A→Bool=>graphExchange H a) := measurable_of_countable _
  exact h₂.comp h₁

theorem measurable_exchange_cover_mass (G : X→A→A→Bool)
    (hG : ∀ a b,Measurable (fun x=>G x a b)) (p : X→A→ℝ)
    (hp : ∀ a,Measurable (fun x=>p x a)) :
    Measurable (fun x=>∑ a,if graphExchange (G x) a≠a then p x a else 0) := by
  apply Finset.measurable_sum
  intro a _
  exact Measurable.ite ((measurableSet_eq_fun (measurable_graphExchange_apply G hG a)
    measurable_const).compl) (hp a) measurable_const

end MultiplicativeConvolutions.MeasurableMaximalExchange
