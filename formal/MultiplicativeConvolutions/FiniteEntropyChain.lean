import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Finite Shannon entropy for actual probability weights, including
the zero-support cases in the conditional chain rule. -/
noncomputable section
namespace MultiplicativeConvolutions.FiniteEntropyChain
open Set Finset
open scoped Classical

def entropyTerm (x : ℝ) : ℝ := -x*Real.log x

def entropy {A : Type*} [Fintype A] (p : A→ℝ) : ℝ := ∑ a,entropyTerm (p a)

theorem entropyTerm_mul {x y : ℝ} (hx : 0≤x) (hy : 0≤y) :
    entropyTerm (x*y)=y*entropyTerm x+x*entropyTerm y := by
  rcases hx.eq_or_lt with hx0|hx0
  · simp [←hx0,entropyTerm]
  rcases hy.eq_or_lt with hy0|hy0
  · simp [←hy0,entropyTerm]
  rw [entropyTerm,Real.log_mul hx0.ne' hy0.ne']
  unfold entropyTerm
  ring

variable {A B : Type*} [Fintype B]

def marginal (j : A→B→ℝ) (a : A) : ℝ := ∑ b,j a b

def cond (j : A→B→ℝ) (a : A) (b : B) : ℝ := j a b/marginal j a

theorem marginal_ge (j : A→B→ℝ) (hj : ∀ a b,0≤j a b) (a : A) (b : B) :
    j a b≤marginal j a := Finset.single_le_sum (fun y _=>hj a y) (Finset.mem_univ b)

theorem marginal_nonneg (j : A→B→ℝ) (hj : ∀ a b,0≤j a b) (a : A) :
    0≤marginal j a := Finset.sum_nonneg (fun b _=>hj a b)

theorem cond_nonneg (j : A→B→ℝ) (hj : ∀ a b,0≤j a b) (a : A) (b : B) :
    0≤cond j a b := div_nonneg (hj a b) (marginal_nonneg j hj a)

theorem cond_sum (j : A→B→ℝ) (a : A) (h : 0<marginal j a) :
    ∑ b,cond j a b=1 := by
  simp_rw [cond,div_eq_mul_inv,←Finset.sum_mul]
  exact mul_inv_cancel₀ h.ne'

theorem entropy_fixed_cond (j : A→B→ℝ) (hj : ∀ a b,0≤j a b) (a : A) :
    (∑ b,entropyTerm (j a b))=
      entropyTerm (marginal j a)+marginal j a*entropy (cond j a) := by
  rcases (marginal_nonneg j hj a).eq_or_lt with h|h
  · have hz (b : B) : j a b=0 := le_antisymm (h ▸ marginal_ge j hj a b) (hj a b)
    simp [hz,entropyTerm,←h]
  have H (b : B) : j a b=marginal j a*cond j a b := by
    rw [cond]
    field_simp [ne_of_gt h]
  calc
    _ = ∑ b,(cond j a b*entropyTerm (marginal j a)+marginal j a*entropyTerm (cond j a b)) := by
      apply Finset.sum_congr rfl
      intro b _
      exact (congrArg entropyTerm (H b)).trans (entropyTerm_mul h.le (cond_nonneg j hj a b))
    _ = _ := by
      rw [Finset.sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum,cond_sum j a h,one_mul,entropy]

theorem entropy_joint_chain [Fintype A] (j : A→B→ℝ) (hj : ∀ a b,0≤j a b) :
    entropy (fun p : A×B=>j p.1 p.2)=
      entropy (marginal j)+∑ a,marginal j a*entropy (cond j a) := by
  unfold entropy
  rw [Fintype.sum_prod_type]
  simp_rw [entropy_fixed_cond j hj]
  rw [Finset.sum_add_distrib]
  rfl

end MultiplicativeConvolutions.FiniteEntropyChain
