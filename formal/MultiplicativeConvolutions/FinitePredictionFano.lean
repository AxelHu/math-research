import MultiplicativeConvolutions.FiniteEntropyRefinement
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-! A finite predictor with error probability ε costs
binaryEntropy ε + ε log(card labels) conditional entropy. -/
noncomputable section
namespace MultiplicativeConvolutions.FinitePredictionFano

open Set
open MultiplicativeConvolutions.FiniteEntropyChain
open MultiplicativeConvolutions.FiniteEntropyComparison
open MultiplicativeConvolutions.FiniteEntropyCapacity
open MultiplicativeConvolutions.FiniteEntropyConditioning
open scoped Classical BigOperators

variable {A : Type*} [Fintype A]

def errorJoint (p : A→ℝ) (guess : A) (b : Bool) (a : A) : ℝ :=
  if b=decide (a≠guess) then p a else 0

omit [Fintype A] in
theorem errorJoint_column (p : A→ℝ) (guess a : A) :
    column (errorJoint p guess) a=p a := by
  unfold column errorJoint
  rw [Finset.sum_eq_single (decide (a≠guess))]
  · simp
  · intro b _ hb
    rw [if_neg hb]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

theorem one_prediction_fano (p : A→ℝ) (guess : A) (hp : ∀ a,0≤p a) :
    entropy p≤entropy (marginal (errorJoint p guess))+
      marginal (errorJoint p guess) true*Real.log (Fintype.card A) := by
  let j := errorJoint p guess
  have hj (b a) : 0≤j b a := by unfold j errorJoint; split; exact hp a; exact le_rfl
  have hM : marginal (fun a b=>j b a)=p := funext (errorJoint_column p guess)
  have hChain := entropy_joint_chain j hj
  have H := entropy_marginal_le_joint (fun a b=>j b a) (fun a b=>hj b a)
  rw [hM,flipped_joint_entropy_eq,hChain] at H
  have hGood : marginal j false*entropy (FiniteEntropyChain.cond j false)≤0 := by
    have hM₀ := marginal_nonneg j hj false
    rcases hM₀.eq_or_lt with he|he
    · simp [←he]
    · have hb : entropy (FiniteEntropyChain.cond j false)≤Real.log ({guess}:Finset A).card :=
        entropy_le_log_supported _ (cond_nonneg j hj false) (cond_sum j false he) {guess}
          (fun a ha=>by
            have hne : a≠guess := fun e=>ha (Finset.mem_singleton.mpr e)
            simp [FiniteEntropyChain.cond,j,errorJoint,hne])
      have hc : entropy (FiniteEntropyChain.cond j false)≤0 := by simpa using hb
      exact mul_nonpos_of_nonneg_of_nonpos he.le hc
  have hBad : marginal j true*entropy (FiniteEntropyChain.cond j true)≤
      marginal j true*Real.log (Fintype.card A) := by
    have hM₀ := marginal_nonneg j hj true
    rcases hM₀.eq_or_lt with he|he
    · simp [←he]
    · have hb := entropy_le_log_supported _ (cond_nonneg j hj true) (cond_sum j true he) Finset.univ
        (fun a ha=>False.elim (ha (Finset.mem_univ a)))
      exact mul_le_mul_of_nonneg_left (by simpa only [Finset.card_univ] using hb) he.le
  rw [Fintype.sum_bool] at H
  linarith only [H,hGood,hBad]

variable {B : Type*} [Fintype B]

theorem finite_conditional_prediction_fano (j : B→A→ℝ) (predict : B→A)
    (hj : ∀ b a,0≤j b a) (h1 : ∑ b,marginal j b=1) :
    let q (u : Bool) := ∑ b,marginal j b*marginal (errorJoint (FiniteEntropyChain.cond j b) (predict b)) u
    conditionalEntropy j≤entropy q+q true*Real.log (Fintype.card A) := by
  intro q
  let p (b : B) (u : Bool) := marginal (errorJoint (FiniteEntropyChain.cond j b) (predict b)) u
  have hp (b u) : 0≤p b u := by
    apply Finset.sum_nonneg
    intro a _
    unfold errorJoint
    split
    · exact cond_nonneg j hj b a
    · exact le_rfl
  have H := entropy_mixture_ge (marginal j) p (marginal_nonneg j hj) h1 hp
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun b _=>
    mul_le_mul_of_nonneg_left (one_prediction_fano (FiniteEntropyChain.cond j b) (predict b)
      (cond_nonneg j hj b)) (marginal_nonneg j hj b))
  change conditionalEntropy j≤(∑ b,marginal j b*(entropy (p b)+p b true*Real.log (Fintype.card A))) at h
  simp only [mul_add,←mul_assoc,Finset.sum_add_distrib,←Finset.sum_mul] at h
  exact h.trans (add_le_add_left H _)

end MultiplicativeConvolutions.FinitePredictionFano
