import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! Domination after averaging over a normal subgroup. The incoming
parameter and the coset need not be independent. -/

namespace ObservedBands

open Finset
variable {I T C : Type*} [Fintype I] [Fintype T] [Fintype C]

/-- The cell chosen by a stopping event can depend arbitrarily on the
parameter. Pay the number of cosets and lengths, not of prefixes. -/
theorem restore (p : I → ℝ) (q : I → T → ℝ) (tag : I → T → C)
    (b : I → C → ℝ) (v : I → T → ℝ)
    {a ε : ℝ} (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i ≤ 1)
    (hq : ∀ i t, 0 ≤ q i t) (ht : ∀ i, ∑ t, q i t ≤ 1)
    (he : 0 ≤ ε) (hb : ∀ i c, 0 ≤ b i c)
    (approx : ∀ i t, v i t ≤ b i (tag i t) + ε)
    (av : ∀ c, ∑ i, p i * b i c ≤ a) :
    (∑ i, p i * ∑ t, q i t * v i t) ≤ (Fintype.card C:ℝ) * a + ε := by
  have h (i : I) : (∑ t, q i t * v i t) ≤ ∑ c, b i c + ε := by
    have h0 : 0 ≤ (∑ c, b i c) + ε :=
      add_nonneg (sum_nonneg fun _ _ => hb _ _) he
    refine le_trans ?_ (mul_le_of_le_one_left h0 (ht i))
    rw [sum_mul]
    refine sum_le_sum fun t _ => mul_le_mul_of_nonneg_left
      (le_trans (approx _ _) (add_le_add_left ?_ _)) (hq _ _)
    exact single_le_sum (f := b i) (fun c _ => hb i c) (mem_univ (tag i t))
  calc
    _ ≤ ∑ i, p i * ((∑ c, b i c) + ε) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hp i)
    _ = (∑ c, ∑ i, p i*b i c) + (∑ i, p i)*ε := by
      simp only [mul_add,mul_sum,sum_add_distrib,sum_mul]
      exact congrArg (· + ∑ i, p i*ε) sum_comm
    _ ≤ (∑ _c : C, a) + ε :=
      add_le_add (sum_le_sum fun c _ => av c) (mul_le_of_le_one_left he hn)
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]

end ObservedBands
