import ConditionalPowers.HistoryBlockKernel
import ConditionalPowers.ConditionalCenters

/-! Exact conditional means for the terminal geometric observation of
a finite block law. The block kernel decomposes at the actual
intermediate node; this is the finite law-of-total-expectation step. -/
noncomputable section
namespace ConditionalPowers.HistoryMean
open Finset HistoryBlockKernel ConditionalCenters
open scoped RealInnerProductSpace
variable {I V : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] in
theorem block_kernel_append (K : ℕ→I→I→ℝ) (m : ℕ) :
    ∀ n k i j, blockKernel K n (m+k) i j=
      ∑ l,blockKernel K n m i l*blockKernel K (n+m) k l j := by
  induction m with
  | zero =>
    intro n k i j
    simp only [zero_add,Nat.add_zero,blockKernel,ite_mul,one_mul,zero_mul]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  | succ m ih =>
    intro n k i j
    rw [show m+1+k=(m+k)+1 by omega]
    simp only [blockKernel,ih,Finset.mul_sum,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
    rw [show n+(m+1)=n+1+m by omega]

def meanAt (K : ℕ→I→I→ℝ) (Z : I→V) (N n : ℕ) (i : I) : V :=
  ∑ j,blockKernel K n (N-n) i j • Z j

theorem actual_mean_at_terminal (K : ℕ→I→I→ℝ) (Z : I→V) (N : ℕ) (i : I) :
    meanAt K Z N N i=Z i := by
  simp [meanAt,blockKernel,ite_smul]

theorem actual_mean_through_block (K : ℕ→I→I→ℝ) (Z : I→V) {N n m : ℕ} (h : n+m≤N)
    (i : I) :
    meanAt K Z N n i = ∑ l,blockKernel K n m i l • meanAt K Z N (n+m) l := by
  unfold meanAt
  rw [show N-n=m+(N-(n+m)) by omega]
  have he (j : I) := block_kernel_append K m n (N-(n+m)) i j
  simp_rw [he,Finset.sum_smul,mul_smul,Finset.smul_sum]
  exact Finset.sum_comm

theorem vector_mean_increment (K : ℕ→I→I→ℝ) (Z : I→V) {N n m : ℕ} (h : n+m≤N)
    (hK1 : ∀ n i,∑ j,K n i j=1) (i : I) :
    (∑ l,blockKernel K n m i l • (meanAt K Z N (n+m) l-meanAt K Z N n i))=0 := by
  simp only [smul_sub,Finset.sum_sub_distrib,← actual_mean_through_block K Z h i,
    ← Finset.sum_smul,block_kernel_mass K hK1,one_smul,sub_self]

theorem meanAt_within (K : ℕ→I→I→ℝ) (Z : I→V) (N n : ℕ) (i : I)
    (hK : ∀ n i j,0≤K n i j) (hK1 : ∀ n i,∑ j,K n i j=1)
    (c : V) (r : ℝ) (hZ : ∀ j,blockKernel K n (N-n) i j≠0→‖Z j-c‖≤r) :
    ‖meanAt K Z N n i-c‖≤r :=
  barycenter_ball (blockKernel K n (N-n) i) Z (block_kernel_nonneg K hK (N-n) n i)
    (block_kernel_mass K hK1 (N-n) n i) c r hZ

theorem centered_projected_increment (K : ℕ→I→I→ℝ) (Z : I→V) {N n m : ℕ} (h : n+m≤N)
    (hK1 : ∀ n i,∑ j,K n i j=1) (i : I) (ξ : V) (s : ℝ) :
    (∑ l,blockKernel K n m i l*⟪ξ,s • (meanAt K Z N (n+m) l-meanAt K Z N n i)⟫)=0 := by
  have H : (∑ l,blockKernel K n m i l • (s • (meanAt K Z N (n+m) l-meanAt K Z N n i)))=0 := by
    simp_rw [smul_comm _ s,← Finset.smul_sum,vector_mean_increment K Z h hK1 i,smul_zero]
  have H' := congrArg (fun x : V=>⟪ξ,x⟫) H
  simpa only [inner_sum,real_inner_smul_right,inner_zero_right] using H'

end ConditionalPowers.HistoryMean
