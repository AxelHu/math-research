import MultiplicativeConvolutions.FiniteEntropyRefinement

/-! A finite channel indexed by a deterministically selected input
has the same conditional output entropy before or after forgetting
the selection mechanism. -/
noncomputable section
namespace MultiplicativeConvolutions.SelectedChannelConditionalEntropy

open MultiplicativeConvolutions.FiniteEntropyChain
open MultiplicativeConvolutions.FiniteEntropyComparison
open MultiplicativeConvolutions.FiniteEntropyConditioning
open scoped Classical BigOperators

variable {A W Y : Type*} [Fintype A] [Fintype W] [Fintype Y]

omit [Fintype W] in
theorem channel_conditional_entropy (p : A→ℝ) (z : A→W) (K : W→Y→ℝ)
    (hK : ∀ w,∑ y,K w y=1) :
    conditionalEntropy (fun a y=>p a*K (z a) y)=∑ a,p a*entropy (K (z a)) := by
  let j (a : A) (y : Y) := p a*K (z a) y
  have hM (a : A) : marginal j a=p a := by
    unfold marginal j
    rw [←Finset.mul_sum,hK,mul_one]
  unfold conditionalEntropy
  change (∑ a,marginal j a*entropy (FiniteEntropyChain.cond j a))=_
  apply Finset.sum_congr rfl
  intro a _
  rw [hM]
  by_cases h : p a=0
  · simp [h]
  · have he : FiniteEntropyChain.cond j a=K (z a) := by
      funext y
      unfold FiniteEntropyChain.cond
      rw [hM]
      exact mul_div_cancel_left₀ _ h
    rw [he]

theorem pushing_weight_sum (p : A→ℝ) (z : A→W) (F : W→ℝ) :
    (∑ w,pushWeight p z w*F w)=∑ a,p a*F (z a) := by
  unfold pushWeight
  simp only [Finset.sum_mul,Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single (z a)]
  · simp
  · intro w _ h
    simp [Ne.symm h]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

theorem selected_channel_conditional_entropy (p : A→ℝ) (z : A→W) (K : W→Y→ℝ)
    (hK : ∀ w,∑ y,K w y=1) :
    conditionalEntropy (fun a y=>p a*K (z a) y)=
      conditionalEntropy (fun w y=>pushWeight p z w*K w y) := by
  have hR := channel_conditional_entropy (pushWeight p z) id K hK
  change conditionalEntropy (fun w y=>pushWeight p z w*K w y)=∑ w,pushWeight p z w*entropy (K w) at hR
  rw [channel_conditional_entropy p z K hK,hR]
  exact (pushing_weight_sum p z (fun w=>entropy (K w))).symm

end MultiplicativeConvolutions.SelectedChannelConditionalEntropy
