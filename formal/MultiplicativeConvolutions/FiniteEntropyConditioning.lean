import MultiplicativeConvolutions.FiniteEntropyComparison
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Jensen

/-! Conditional entropy decreases when an actual finite observation
is refined. The row argument includes zero-probability cells and is
usable within each previously observed grid cell. -/
noncomputable section
namespace MultiplicativeConvolutions.FiniteEntropyConditioning

open MultiplicativeConvolutions.FiniteEntropyChain
open scoped Classical BigOperators
variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

theorem entropy_mixture_ge (m : A→ℝ) (f : A→B→ℝ)
    (hm : ∀ a,0≤m a) (h1 : ∑ a,m a=1) (hf : ∀ a b,0≤f a b) :
    (∑ a,m a*entropy (f a)) ≤ entropy (fun b=>∑ a,m a*f a b) := by
  unfold entropy
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro b _
  simpa only [smul_eq_mul,entropyTerm,Real.negMulLog] using
    Real.concaveOn_negMulLog.le_map_sum (t:=Finset.univ) (w:=m) (p:=fun a=>f a b)
      (fun a _=>hm a) h1 (fun a _=>hf a b)

def total (j : A→B→ℝ) : ℝ := ∑ a,marginal j a

def column (j : A→B→ℝ) (b : B) : ℝ := ∑ a,j a b

theorem normalized_row_mixture (j : A→B→ℝ) (hj : ∀ a b,0≤j a b)
    (b : B) : (∑ a,(marginal j a/total j)*FiniteEntropyChain.cond j a b)=column j b/total j := by
  rw [column,show (∑ a,j a b)/total j=∑ a,j a b/total j by
    simp only [div_eq_mul_inv,Finset.sum_mul]]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : marginal j a=0
  · have hz : j a b=0 := le_antisymm (ha ▸ marginal_ge j hj a b) (hj a b)
    simp [ha,hz]
  · unfold FiniteEntropyChain.cond
    field_simp [ha]

theorem row_conditioning_reduces (j : A→B→ℝ) (hj : ∀ a b,0≤j a b) :
    (∑ a,marginal j a*entropy (FiniteEntropyChain.cond j a))≤
      total j*entropy (fun b=>column j b/total j) := by
  have hT : 0≤total j := Finset.sum_nonneg fun a _=>marginal_nonneg j hj a
  rcases hT.eq_or_lt with h0|ht
  · have hz (a : A) : marginal j a=0 := by
      apply le_antisymm _ (marginal_nonneg j hj a)
      have H : marginal j a≤total j :=
        Finset.single_le_sum (fun k _=>marginal_nonneg j hj k) (Finset.mem_univ a)
      exact H.trans h0.ge
    simp [hz,←h0]
  · have hnorm : (∑ a,marginal j a/total j)=1 := by
      simp only [div_eq_mul_inv,←Finset.sum_mul]
      exact mul_inv_cancel₀ ht.ne'
    have H := entropy_mixture_ge (fun a=>marginal j a/total j) (FiniteEntropyChain.cond j)
      (fun a=>div_nonneg (marginal_nonneg j hj a) ht.le) hnorm (cond_nonneg j hj)
    simp_rw [normalized_row_mixture j hj] at H
    rw [mul_comm (total j)]
    apply (div_le_iff₀ ht).mp
    rw [show (∑ a,marginal j a*entropy (FiniteEntropyChain.cond j a))/total j =
        ∑ a,(marginal j a*entropy (FiniteEntropyChain.cond j a))/total j by
      simp only [div_eq_mul_inv,Finset.sum_mul]]
    convert H using 1
    apply Finset.sum_congr rfl
    intro a _
    ring

def conditionalEntropy (j : A→B→ℝ) : ℝ := ∑ a,marginal j a*entropy (FiniteEntropyChain.cond j a)

theorem conditioning_on_extra_reduces (j : A→B→C→ℝ) (hj : ∀ a b c,0≤j a b c) :
    conditionalEntropy (fun ab : A×B => j ab.1 ab.2) ≤
      conditionalEntropy (fun a c => column (j a) c) := by
  unfold conditionalEntropy
  rw [Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro a _
  have hM : marginal (fun a c=>column (j a) c) a=total (j a) := by
    unfold total marginal column
    exact Finset.sum_comm
  have he : FiniteEntropyChain.cond (fun a c=>column (j a) c) a =
      fun b=>column (j a) b/total (j a) := by
    funext b
    change column (j a) b/(marginal (fun a c=>column (j a) c) a)=_
    rw [hM]
  rw [hM,he]
  exact row_conditioning_reduces (j a) (hj a)

end MultiplicativeConvolutions.FiniteEntropyConditioning
