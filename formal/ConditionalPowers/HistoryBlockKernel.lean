import Mathlib.Algebra.BigOperators.Module
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic

/-! Advancing any fixed number of levels in a finite nonstationary
history tree. Conditional means of the terminal vector agree with
the expected conditional means at the later common block. -/
noncomputable section
namespace ConditionalPowers.HistoryBlockKernel
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

def blockKernel (K : ℕ→I→I→ℝ) : ℕ→ℕ→I→I→ℝ
  | _,0,i,j=>if i=j then 1 else 0
  | n,h+1,i,j=>∑ l,K n i l*blockKernel K (n+1) h l j

theorem block_kernel_nonneg (K : ℕ→I→I→ℝ) (hK : ∀ n i j,0≤K n i j) :
    ∀ h n i j,0≤blockKernel K n h i j := by
  intro h
  induction h with
  | zero =>
    intro n i j
    by_cases e : i=j <;> simp [blockKernel,e]
  | succ h ih =>
    intro n i j
    simp only [blockKernel]
    exact Finset.sum_nonneg fun l _=>mul_nonneg (hK n i l) (ih (n+1) l j)

theorem block_kernel_mass (K : ℕ→I→I→ℝ) (hK : ∀ n i,∑ j,K n i j=1) :
    ∀ h n i,∑ j,blockKernel K n h i j=1 := by
  intro h
  induction h with
  | zero =>
    intro n i
    simp [blockKernel]
  | succ h ih =>
    intro n i
    simp only [blockKernel]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum,ih,mul_one,hK]

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem expected_conditional_mean (K : ℕ→I→I→ℝ) (m : ℕ→I→V)
    (hM : ∀ n i,m n i=∑ j,K n i j • m (n+1) j) :
    ∀ h n i, ∑ j, blockKernel K n h i j • m (n+h) j=m n i := by
  intro h
  induction h with
  | zero =>
    intro n i
    simp [blockKernel,ite_smul]
  | succ h ih =>
    intro n i
    simp only [blockKernel,sum_smul]
    rw [Finset.sum_comm]
    have he : n+(h+1)=n+1+h := by omega
    simp_rw [he,← smul_smul,← Finset.smul_sum,ih]
    exact (hM n i).symm

theorem centered_increment (K : ℕ→I→I→ℝ) (m : ℕ→I→V)
    (hK : ∀ n i,∑ j,K n i j=1)
    (hM : ∀ n i,m n i=∑ j,K n i j • m (n+1) j)
    (h n : ℕ) (i : I) (s : ℝ) :
    (∑ j,blockKernel K n h i j • (s • (m (n+h) j-m n i)))=0 := by
  have hm := expected_conditional_mean K m hM h n i
  have hMass := block_kernel_mass K hK h n i
  simp_rw [smul_comm _ s,← Finset.smul_sum,smul_sub,Finset.sum_sub_distrib,
    hm,← Finset.sum_smul,hMass,one_smul,sub_self,smul_zero]

end ConditionalPowers.HistoryBlockKernel
