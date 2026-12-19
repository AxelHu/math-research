import MultiplicativeConvolutions.DisplacementEntropyDeficit

/-! Conditional fine-minus-coarse entropy for nested labels is
itself a conditional entropy. Extra conditioning cannot enlarge it. -/
noncomputable section
namespace MultiplicativeConvolutions.ConditionalNestedIncrement

open MultiplicativeConvolutions.FiniteEntropyChain
open MultiplicativeConvolutions.FiniteEntropyComparison
open MultiplicativeConvolutions.FiniteEntropyConditioning
open MultiplicativeConvolutions.FiniteEntropyCapacity
open MultiplicativeConvolutions.DisplacementEntropyDeficit
open scoped Classical BigOperators

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

theorem conditional_entropy_determined (j : A→B→ℝ) (hj : ∀ a b,0≤j a b)
    (f : A→B) (hDet : ∀ a b,b≠f a→j a b=0) :
    conditionalEntropy j=0 := by
  unfold conditionalEntropy
  apply Finset.sum_eq_zero
  intro a _
  rcases (marginal_nonneg j hj a).eq_or_lt with h0|h0
  · simp [←h0]
  · have hC : entropy (FiniteEntropyChain.cond j a)≤Real.log ({f a}:Finset B).card :=
      entropy_le_log_supported _ (cond_nonneg j hj a) (cond_sum j a h0) {f a}
        (fun b hb=>by simp [FiniteEntropyChain.cond,hDet a b (fun h=>hb (Finset.mem_singleton.mpr h))])
    have hN : 0≤entropy (FiniteEntropyChain.cond j a) := Finset.sum_nonneg
      (fun b _=>entropyTerm_nonneg (cond_nonneg j hj a b) (cond_le_one j hj a b))
    have hS : entropy (FiniteEntropyChain.cond j a)≤0 := by simpa using hC
    rw [le_antisymm hS hN,mul_zero]

theorem conditional_nested_increment (j : A→B→C→ℝ) (hj : ∀ a b c,0≤j a b c)
    (coarse : B→C) (hD : ∀ a b c,c≠coarse b→j a b c=0) :
    conditionalEntropy (fun a b=>marginal (j a) b)-conditionalEntropy (fun a c=>column (j a) c)=
      conditionalEntropy (fun ac : A×C=>fun b=>j ac.1 b ac.2) := by
  have h0 := conditional_entropy_determined (fun ab : A×B=>fun c=>j ab.1 ab.2 c)
    (fun ab c=>hj ab.1 ab.2 c) (fun ab=>coarse ab.2) (fun ab=>hD ab.1 ab.2)
  rw [conditional_entropy_subtract_overlap j hj,h0,add_zero]

variable {W : Type*} [Fintype W]

theorem nested_increment_extra_conditioning (j : W→A→B→C→ℝ) (hj : ∀ w a b c,0≤j w a b c)
    (coarse : B→C) (hD : ∀ w a b c,c≠coarse b→j w a b c=0) :
    conditionalEntropy (fun wa : W×A=>fun b=>∑ c,j wa.1 wa.2 b c)-
      conditionalEntropy (fun wa : W×A=>fun c=>∑ b,j wa.1 wa.2 b c)≤
    conditionalEntropy (fun w b=>∑ c,∑ a,j w a b c)-
      conditionalEntropy (fun w c=>∑ b,∑ a,j w a b c) := by
  let L (p : W×A) b c := j p.1 p.2 b c
  let R w b c := ∑ a,j w a b c
  have hL := conditional_nested_increment L (fun p b c=>hj p.1 p.2 b c) coarse (fun p=>hD p.1 p.2)
  have hR := conditional_nested_increment R (fun w b c=>Finset.sum_nonneg fun a _=>hj w a b c) coarse
    (fun w b c hc=>Finset.sum_eq_zero fun a _=>hD w a b c hc)
  change conditionalEntropy (fun p : W×A=>fun b=>marginal (L p) b)-
      conditionalEntropy (fun p : W×A=>fun c=>column (L p) c)≤
    conditionalEntropy (fun w b=>marginal (R w) b)-conditionalEntropy (fun w c=>column (R w) c)
  rw [hL,hR]
  have h := conditioning_on_extra_reduces (fun (wc : W×C) a b=>j wc.1 a b wc.2)
    (fun wc a b=>hj wc.1 a b wc.2)
  change conditionalEntropy (fun ((wc,a):((W×C)×A)) b=>j wc.1 a b wc.2)≤
    conditionalEntropy (fun wc : W×C=>fun b=>R wc.1 b wc.2) at h
  have hE : conditionalEntropy (fun ((wc,a):((W×C)×A)) b=>j wc.1 a b wc.2)=
      conditionalEntropy (fun (pac : (W×A)×C) b=>L pac.1 b pac.2) := by
    unfold conditionalEntropy
    simp only [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro w _
    exact Finset.sum_comm
  rw [hE] at h
  exact h

end MultiplicativeConvolutions.ConditionalNestedIncrement
