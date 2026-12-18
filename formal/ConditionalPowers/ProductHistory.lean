import ConditionalPowers.HistoryBlockKernel
import ConditionalPowers.NormalizedCopies

/-! The exact product of histories at common block times. The
independence is between copies after conditioning on the tuple of
current nodes, not between successive increments of a history. -/
noncomputable section
namespace ConditionalPowers.ProductHistory
open Finset HistoryBlockKernel NormalizedCopies
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]

def productHistoryMass (p : ℕ→J→I→ℝ) (n : ℕ) (w : J→I) :=
  ∏ j,p n j (w j)

def productHistoryKernel (K : ℕ→J→I→I→ℝ) (n : ℕ) (v w : J→I) :=
  ∏ j,K n j (v j) (w j)

theorem product_history_mass_total (p : ℕ→J→I→ℝ) (n : ℕ)
    (h : ∀ j,∑ i,p n j i=1) :
    ∑ w,productHistoryMass p n w=1 := by
  unfold productHistoryMass
  rw [← Fintype.prod_sum]
  simp only [h,Finset.prod_const_one]

theorem product_history_kernel_total (K : ℕ→J→I→I→ℝ) (n : ℕ) (v : J→I)
    (h : ∀ j i,∑ k,K n j i k=1) :
    ∑ w,productHistoryKernel K n v w=1 := by
  unfold productHistoryKernel
  rw [← Fintype.prod_sum]
  simp only [h,Finset.prod_const_one]

theorem product_history_recurrence (p : ℕ→J→I→ℝ) (K : ℕ→J→I→I→ℝ)
    (h : ∀ n j i,p (n+1) j i=∑ k,p n j k*K n j k i) :
    ∀ n w,productHistoryMass p (n+1) w=
      ∑ v,productHistoryMass p n v*productHistoryKernel K n v w := by
  intro n w
  unfold productHistoryMass productHistoryKernel
  simp_rw [h]
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun v _=>Finset.prod_mul_distrib

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

omit [Fintype I] [DecidableEq J] in
theorem normalized_history_increment (m : ℕ→J→I→V)
    (n h : ℕ) (prev next : J→I) (s : ℝ) :
    normalizedPosition (fun j i=>s • (m (n+h) j i-m n j (prev j))) next =
      s • (normalizedPosition (m (n+h)) next - normalizedPosition (m n) prev) := by
  unfold normalizedPosition
  simp only [← Finset.smul_sum,Finset.sum_sub_distrib,smul_sub]
  simp_rw [smul_comm (Real.sqrt (Fintype.card J:ℝ))⁻¹ s]

omit [Fintype I] [DecidableEq J] in
theorem target_after_block (m : ℕ→J→I→V) (n h : ℕ) (prev next : J→I)
    (s σ : ℝ) (target : V) :
    (s/σ) • (target-normalizedPosition (m (n+h)) next)=
      σ⁻¹ • (s • (target-normalizedPosition (m n) prev)-
        normalizedPosition (fun j i=>s • (m (n+h) j i-m n j (prev j))) next) := by
  rw [normalized_history_increment,← smul_sub,smul_smul]
  rw [show σ⁻¹*s=s/σ by ring]
  congr 1
  abel

end ConditionalPowers.ProductHistory
