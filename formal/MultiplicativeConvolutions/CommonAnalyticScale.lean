import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic
/-! Choose the precision before positive incidence selection: a single
large exponent works for every possible number of erased lines. -/
namespace MultiplicativeConvolutions.CommonAnalyticScale
open scoped BigOperators

theorem common_scale (r k : ℕ) (β : ℝ) (hβ : 0≤β) (α : Fin r→ℝ) (hα : ∀ i,0<α i) :
    ∃ A : ℝ,0<A ∧ ∀ i : Fin r,β*k<α i*(A-2*k) := by
  let M := ∑ i,β*k/α i
  have hterm (i : Fin r) : 0≤β*k/α i := div_nonneg (mul_nonneg hβ (Nat.cast_nonneg _)) (hα i).le
  have hM : 0≤M := Finset.sum_nonneg (fun i _=>hterm i)
  refine ⟨2*k+M+1,by positivity,fun i=>?_⟩
  have h := Finset.single_le_sum (s:=Finset.univ) (f:=fun j=>β*k/α j) (fun j _=>hterm j) (Finset.mem_univ i)
  have hh : β*k/α i<M+1 := lt_of_le_of_lt h (by linarith)
  have H := (div_lt_iff₀ (hα i)).mp hh
  nlinarith only [H]

end MultiplicativeConvolutions.CommonAnalyticScale
