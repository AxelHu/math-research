import MultiplicativeConvolutions.FiniteEntropyConditioning

/-! The finite conditional entropy of an arbitrary hidden label
cannot decrease when the observation is deterministically coarsened. -/
noncomputable section
namespace MultiplicativeConvolutions.FiniteObservationCoarsening

open MultiplicativeConvolutions.FiniteEntropyChain
open MultiplicativeConvolutions.FiniteEntropyConditioning
open scoped Classical BigOperators

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

def coarsenJoint (j : A→B→ℝ) (f : A→C) (c : C) (b : B) : ℝ :=
  ∑ a,if c=f a then j a b else 0

theorem conditionalEntropy_le_coarsen (j : A→B→ℝ) (hj : ∀ a b,0≤j a b) (f : A→C) :
    conditionalEntropy j≤conditionalEntropy (coarsenJoint j f) := by
  let J (c : C) (a : A) (b : B) := if c=f a then j a b else 0
  have hJ (c a b) : 0≤J c a b := by
    by_cases h : c=f a
    · simp only [J,if_pos h]; exact hj a b
    · simp only [J,if_neg h,le_rfl]
  have h := conditioning_on_extra_reduces J hJ
  have hExact : conditionalEntropy (fun ca : C×A=>J ca.1 ca.2)=conditionalEntropy j := by
    unfold conditionalEntropy
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_eq_single (f a)]
    · have he : J (f a) a=j a := by funext b; simp [J]
      have hM : marginal (fun ca : C×A=>J ca.1 ca.2) (f a,a)=marginal j a := by
        change (∑ b,J (f a) a b)=marginal j a
        rw [he]
        rfl
      have hP : FiniteEntropyChain.cond (fun ca : C×A=>J ca.1 ca.2) (f a,a)=FiniteEntropyChain.cond j a := by
        funext b
        unfold FiniteEntropyChain.cond
        rw [hM]
        change J (f a) a b/marginal j a=j a b/marginal j a
        rw [he]
      rw [hM,hP]
    · intro c _ hc
      have hh : marginal (fun ca : C×A=>J ca.1 ca.2) (c,a)=0 := by
        simp [marginal,J,hc]
      rw [hh,zero_mul]
    · intro hn
      exact False.elim (hn (Finset.mem_univ _))
  rw [hExact] at h
  exact h

end MultiplicativeConvolutions.FiniteObservationCoarsening
