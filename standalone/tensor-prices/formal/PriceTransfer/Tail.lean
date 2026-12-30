module
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Summation with future-dependent weights

At each level a label may depend on all strictly later coordinates.
We prove a counting-measure version, avoiding regularity hypotheses
on conditional probabilities at points of mass zero.
-/

namespace PhasePrices.Transfer

noncomputable section
open Finset Function

variable {ι : Type*} [LinearOrder ι] [Fintype ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] {G : ι → Type*}

/-- Labels are unchanged when a present or earlier coordinate changes. -/
def Future (v : ∀ i, (∀ j, A j) → G i) : Prop :=
  ∀ i j, j ≤ i → ∀ x a, v i (update x j a) = v i x

omit [Fintype ι] [∀ i, Fintype (A i)] in
private def swapAt (i : ι) : Equiv.Perm ((∀ j, A j) × A i) where
  toFun p := (update p.1 i p.2, p.1 i)
  invFun p := (update p.1 i p.2, p.1 i)
  left_inv p := by simp
  right_inv p := by simp

/-- Resample a single coordinate on the full product space. -/
theorem resample (i : ι) (f : (∀ j, A j) → ℝ) :
    (Fintype.card (A i) : ℝ) * ∑ x, f x = ∑ x, ∑ a, f (update x i a) := by
  have he := Fintype.sum_equiv (swapAt (A := A) i)
    (fun p => f p.1) (fun p => f (update p.1 i p.2)) (fun p => by simp [swapAt])
  simpa only [Fintype.sum_prod_type, sum_const, card_univ, nsmul_eq_mul, mul_sum] using he

/-- The bound holds for counting measures of unequal cardinalities at the levels. -/
theorem sum_future [∀ i, Nonempty (A i)]
    (v : ∀ i, (∀ j, A j) → G i) (hv : Future v)
    (w : ∀ i, G i → A i → ℝ) (C : ι → ℝ)
    (hw : ∀ i z a, 0 ≤ w i z a) (hc : ∀ i, 0 ≤ C i)
    (hs : ∀ i z, ∑ a, w i z a ≤ C i) :
    ∑ x : ∀ j, A j, ∏ i, w i (v i x) (x i) ≤ ∏ i, C i := by
  let W (s : Finset ι) (x : ∀ j, A j) := ∏ i ∈ s, w i (v i x) (x i)
  have aux (s : Finset ι) :
      (∏ i ∈ s, (Fintype.card (A i) : ℝ)) * ∑ x, W s x ≤
        (Fintype.card (∀ j, A j) : ℝ) * ∏ i ∈ s, C i := by
    induction s using Finset.induction_on_min with
    | empty => simp [W]
    | insert i s hi ih =>
      have hn : i ∉ s := fun h => (lt_irrefl i) (hi i h)
      have hstep : (Fintype.card (A i) : ℝ) * ∑ x, W (insert i s) x ≤
          C i * ∑ x, W s x := by
        rw [resample, mul_sum]
        apply sum_le_sum
        intro x _
        have hpoint (a : A i) : W (insert i s) (update x i a) = w i (v i x) a * W s x := by
          unfold W
          rw [prod_insert hn, hv i i le_rfl, update_self]
          congr 1
          apply prod_congr rfl
          intro j hj
          rw [hv j i (hi j hj).le, update_of_ne (hi j hj).ne']
        simp_rw [hpoint]
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (hs i (v i x)) (prod_nonneg fun _ _ => hw _ _ _)
      rw [prod_insert hn, prod_insert hn, mul_comm (Fintype.card (A i) : ℝ), mul_assoc]
      refine (mul_le_mul_of_nonneg_left hstep (by positivity)).trans ?_
      rw [mul_left_comm, mul_left_comm (Fintype.card (∀ j, A j) : ℝ)]
      exact mul_le_mul_of_nonneg_left ih (hc i)
  have hu := aux univ
  rw [Fintype.card_pi, Nat.cast_prod] at hu
  exact le_of_mul_le_mul_left hu (by positivity)

end
end PhasePrices.Transfer
