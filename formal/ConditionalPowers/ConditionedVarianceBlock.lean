import ConditionalPowers.HistoryMean
import ConditionalPowers.ConditionalVariance

/-! Actual block covariance from a terminal witness in a finite
conditioned tree. The variance excluded by conditional averaging
is the genuine remaining terminal uncertainty. -/
noncomputable section
namespace ConditionalPowers.ConditionedVarianceBlock
open Finset HistoryMean HistoryBlockKernel ConditionalVariance
open scoped RealInnerProductSpace
variable {I V : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def jointBlock (K : ℕ→I→I→ℝ) (N n m : ℕ) (i j a : I) :=
  blockKernel K n m i j*blockKernel K (n+m) (N-(n+m)) j a

theorem joint_block_row (K : ℕ→I→I→ℝ) (hK1 : ∀ n i,∑ j,K n i j=1)
    (N n m : ℕ) (i j : I) :
    (∑ a,jointBlock K N n m i j a)=blockKernel K n m i j := by
  simp only [jointBlock,← Finset.mul_sum,block_kernel_mass K hK1,mul_one]

theorem block_variance_from_terminal_spread
    (K : ℕ→I→I→ℝ) (Z : I→V) {N n m : ℕ} (i : I)
    (hK : ∀ n i j,0≤K n i j) (hK1 : ∀ n i,∑ j,K n i j=1)
    (ξ : V) (s : ℝ) {r R : ℝ} (hr : 0≤r)
    (hSmall : 1/4≤∑ j,∑ a,if r≤|⟪ξ,s • (Z a-meanAt K Z N n i)⟫| then
      jointBlock K N n m i j a else 0)
    (hR : ∀ j a, |⟪ξ,s • (Z a-meanAt K Z N (n+m) j)⟫|≤R)
    (hRem : R^2≤r^2/8) :
    r^2/8≤∑ j,blockKernel K n m i j*⟪ξ,s • (meanAt K Z N (n+m) j-meanAt K Z N n i)⟫^2 := by
  let W := jointBlock K N n m i
  let x (j a : I) := ⟪ξ,s • Z a⟫
  let q (j : I) := ⟪ξ,s • meanAt K Z N (n+m) j⟫
  let c := ⟪ξ,s • meanAt K Z N n i⟫
  have hW (j a : I) : 0≤W j a :=
    mul_nonneg (block_kernel_nonneg K hK m n i j)
      (block_kernel_nonneg K hK (N-(n+m)) (n+m) j a)
  have h1 : ∑ j,∑ a,W j a≤1 := by
    simp only [W,joint_block_row K hK1,block_kernel_mass K hK1,le_refl]
  have hcent (j : I) : ∑ a,W j a*(x j a-q j)=0 := by
    unfold W jointBlock
    simp_rw [mul_assoc,← Finset.mul_sum]
    unfold x q
    rw [← show ∑ a,blockKernel K (n+m) (N-(n+m)) j a*⟪ξ,s • Z a⟫ = ⟪ξ,s • meanAt K Z N (n+m) j⟫ by
      unfold meanAt
      rw [Finset.smul_sum,inner_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [smul_comm s]
      simp only [real_inner_smul_right]]
    have H : ∑ a,blockKernel K (n+m) (N-(n+m)) j a*
        (⟪ξ,s • Z a⟫-(∑ a,blockKernel K (n+m) (N-(n+m)) j a*⟪ξ,s • Z a⟫))=0 := by
      simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,block_kernel_mass K hK1,one_mul,sub_self]
    rw [H,mul_zero]
  have H := spread_to_conditional_mean W x q c hW h1 hcent hr
    (fun j a=>by simpa only [x,q,smul_sub,inner_sub_right] using hR j a)
    (by simpa only [x,c,W,smul_sub,inner_sub_right] using hSmall) hRem
  simpa only [x,c,q,W,joint_block_row K hK1,smul_sub,inner_sub_right] using H

end ConditionalPowers.ConditionedVarianceBlock
