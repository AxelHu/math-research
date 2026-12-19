import MultiplicativeConvolutions.FiniteEntropyRefinement
import MultiplicativeConvolutions.FiniteEntropyCapacity

/-! A fine-label cap gives an entropy lower bound even after
conditioning on any coarse list of known cardinality. -/
noncomputable section
namespace MultiplicativeConvolutions.DisplacementEntropy

open MultiplicativeConvolutions.FiniteEntropyChain
open MultiplicativeConvolutions.FiniteEntropyConditioning
open MultiplicativeConvolutions.FiniteEntropyComparison
open MultiplicativeConvolutions.FiniteEntropyCapacity
open scoped Classical BigOperators

variable {A B : Type*} [Fintype A] [Fintype B]

theorem entropy_lower_of_atom_cap (p : A→ℝ) (hp : ∀ a,0≤p a) (hSum : ∑ a,p a=1)
    (D : ℝ) (_hD : 0<D) (hCap : ∀ a,p a≤D) :
    -Real.log D≤entropy p := by
  have h (a : A) : p a*(-Real.log D)≤entropyTerm (p a) := by
    rcases (hp a).eq_or_lt with hz|hz
    · simp [←hz,entropyTerm]
    · have hlog := Real.log_le_log hz (hCap a)
      have hMul := mul_le_mul_of_nonneg_left (neg_le_neg hlog) hz.le
      simpa only [entropyTerm,mul_neg,neg_mul] using hMul
  calc
    _ = ∑ a,p a*(-Real.log D) := by rw [←Finset.sum_mul,hSum,one_mul]
    _ ≤ entropy p := Finset.sum_le_sum fun a _=>h a

theorem conditionalEntropy_lower_of_atom_cap (j : B→A→ℝ) (hj : ∀ b a,0≤j b a)
    (hSum : ∑ b,marginal j b=1) (S : Finset B)
    (hSupport : ∀ b,b∉S→marginal j b=0) (D : ℝ) (hD : 0<D)
    (hCap : ∀ a,column j a≤D) :
    -Real.log D-Real.log S.card≤conditionalEntropy j := by
  have hN : ∀ a,0≤column j a := fun a=>Finset.sum_nonneg fun b _=>hj b a
  have hS : ∑ a,column j a=1 := by unfold column; rw [Finset.sum_comm]; exact hSum
  have hE := entropy_lower_of_atom_cap (column j) hN hS D hD hCap
  have hM := entropy_le_log_supported (marginal j) (marginal_nonneg j hj) hSum S hSupport
  have hC := entropy_marginal_le_joint (fun a b=>j b a) (fun a b=>hj b a)
  rw [flipped_joint_entropy_eq,entropy_joint_chain j hj] at hC
  change entropy (column j)≤entropy (marginal j)+conditionalEntropy j at hC
  linarith only [hE,hM,hC]

end MultiplicativeConvolutions.DisplacementEntropy
