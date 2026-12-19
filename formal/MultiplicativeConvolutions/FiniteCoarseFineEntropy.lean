import MultiplicativeConvolutions.FiniteEntropyRefinement

/-! The finite information inequality in the paper's clock-block
superadditivity proof. The only two errors are coarse-grid ambiguity
from the fine grid and from the stopped prefix. -/
noncomputable section
namespace MultiplicativeConvolutions.FiniteCoarseFineEntropy
open MultiplicativeConvolutions.FiniteEntropyChain
open MultiplicativeConvolutions.FiniteEntropyComparison
open MultiplicativeConvolutions.FiniteEntropyConditioning
open MultiplicativeConvolutions.FiniteEntropyCapacity
open MultiplicativeConvolutions.FiniteEntropyRefinement
open scoped Classical BigOperators
variable {A B W : Type*} [Fintype A] [Fintype B] [Fintype W]

def coarseFine (j : W→A→B→ℝ) (a : A) (b : B) : ℝ := ∑ w,j w a b

theorem conditioned_pair_flip (j : W→A→B→ℝ) :
    conditionalEntropy (fun (wa : W×A) b=>j wa.1 wa.2 b) =
      conditionalEntropy (fun (aw : A×W) b=>j aw.2 aw.1 b) := by
  unfold conditionalEntropy
  simp only [Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem finite_clock_entropy_superadditivity (j : W→A→B→ℝ) (hj : ∀ w a b,0≤j w a b)
    (E₀ E₁ : ℝ)
    (hc : conditionalEntropy (fun w a=>marginal (j w) a)≤E₀)
    (hf : conditionalEntropy (fun b a=>coarseFine j a b)≤E₁) :
    entropy (marginal (fun b a=>coarseFine j a b))≥
      entropy (marginal (coarseFine j))+
        conditionalEntropy (fun w b=>column (j w) b)-E₀-E₁ := by
  have hab (a : A) (b : B) : 0≤coarseFine j a b := Finset.sum_nonneg fun w _=>hj w a b
  have hchain₁ := entropy_joint_chain (coarseFine j) hab
  have hchain₂ := entropy_joint_chain (fun b a=>coarseFine j a b) (fun b a=>hab a b)
  rw [flipped_joint_entropy_eq] at hchain₂
  have he : entropy (marginal (coarseFine j))+conditionalEntropy (coarseFine j)=
      entropy (marginal (fun b a=>coarseFine j a b))+conditionalEntropy (fun b a=>coarseFine j a b) :=
    hchain₁.symm.trans hchain₂
  have hcond := conditioning_on_extra_reduces (fun a w b=>j w a b) (fun a w b=>hj w a b)
  change conditionalEntropy (fun (aw : A×W) b=>j aw.2 aw.1 b) ≤
    conditionalEntropy (coarseFine j) at hcond
  rw [←conditioned_pair_flip] at hcond
  linarith [fine_given_prefix_le_coarse_plus_refined j hj]

theorem finite_clock_entropy_with_lists (j : W→A→B→ℝ) (hj : ∀ w a b,0≤j w a b)
    (hmW : ∑ w,marginal (fun w a=>marginal (j w) a) w=1)
    (hmB : ∑ b,marginal (fun b a=>coarseFine j a b) b=1)
    (S : W→Finset A) (T : B→Finset A) {K J : ℕ}
    (hS : ∀ w a,a∉S w→marginal (j w) a=0)
    (hT : ∀ b a,a∉T b→coarseFine j a b=0)
    (hK : ∀ w,(S w).card≤K) (hJ : ∀ b,(T b).card≤J) :
    entropy (marginal (fun b a=>coarseFine j a b))≥
      entropy (marginal (coarseFine j))+
        conditionalEntropy (fun w b=>column (j w) b)-Real.log K-Real.log J := by
  apply finite_clock_entropy_superadditivity j hj
  · exact cond_entropy_le_log_of_lists _ (fun w a=>marginal_nonneg _ (hj w) a) hmW S hS hK
  · exact cond_entropy_le_log_of_lists _ (fun b a=>Finset.sum_nonneg fun w _=>hj w a b) hmB T hT hJ

end MultiplicativeConvolutions.FiniteCoarseFineEntropy
