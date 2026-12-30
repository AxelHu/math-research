module
public import PriceTransfer.Affinity

@[expose] public section

/-!
# A two-sided triangular projection inequality

The frequency lists need only be related by a bijection. No
probabilistic independence of that joint coupling is assumed.
Both marginal coefficient arrays factor into one block per level.
-/

namespace PhasePrices.Transfer

noncomputable section
open Finset

variable {ι : Type*} [LinearOrder ι] [Fintype ι]
    {A B G : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)]
    [∀ i, Fintype (G i)] [∀ i, DecidableEq (G i)] [∀ i, AddCommGroup (G i)]

/-- At a matched pair of lists the projected sum can be recovered from
either strict tail. The two prediction rules need not be the same. -/
structure Common (e : (∀ i, A i) ≃ (∀ i, B i))
    (p : ∀ i, A i → G i) (q : ∀ i, B i → G i) where
  left : ∀ i, (∀ j, A j) → G i
  right : ∀ i, (∀ j, B j) → G i
  left_future : Future left
  right_future : Future right
  left_eq : ∀ i x, left i x = p i (x i) + q i (e x i)
  right_eq : ∀ i x, right i (e x) = left i x

variable {e : (∀ i, A i) ≃ (∀ i, B i)} {p : ∀ i, A i → G i} {q : ∀ i, B i → G i}

/-- The only estimates supplied to the global upper boundary are
one-level Hellinger bounds. The conclusion has no loss per level. -/
theorem Common.bound (c : Common e p q)
    (a : ∀ i, A i → ℝ) (b : ∀ i, B i → ℝ) (d : ∀ i, G i → ℝ) (C : ι → ℝ)
    (hc : ∀ i, 0 ≤ C i)
    (h : ∀ i v, Real.exp (d i v) * affinity (p i) (q i) (a i) (b i) v ≤ C i) :
    ∑ x : ∀ i, A i, ∏ i, (Real.exp (d i (c.left i x)) * a i (x i) * b i (e x i))
      ≤ ∏ i, C i := by
  let u i := tilted (p i) (q i) (a i) (b i) (d i)
  let v i := tilted (q i) (p i) (b i) (a i) (d i)
  let U (x : ∀ i, A i) := ∏ i, u i (c.left i x) (x i)
  let V (y : ∀ i, B i) := ∏ i, v i (c.right i y) (y i)
  have hu (x) : 0 ≤ U x := prod_nonneg fun _ _ => tilted_nonneg ..
  have hv (y) : 0 ≤ V y := prod_nonneg fun _ _ => tilted_nonneg ..
  have hU : ∑ x, U x ≤ ∏ i, C i :=
    sum_future c.left c.left_future u C (fun _ _ _ => tilted_nonneg ..) hc
      (fun i z => by unfold u; rw [sum_tilted]; exact h i z)
  have hV : ∑ x, V (e x) ≤ ∏ i, C i := by
    rw [Equiv.sum_comp e V]
    exact sum_future c.right c.right_future v C (fun _ _ _ => tilted_nonneg ..) hc
      (fun i z => by unfold v; rw [sum_tilted, affinity_symm]; exact h i z)
  calc
    _ ≤ ∑ x, √(U x) * √(V (e x)) := by
      apply sum_le_sum
      intro x _
      rw [← Real.sqrt_mul (hu x)]
      have he : U x * V (e x) =
          (∏ i, Real.exp (d i (c.left i x)) * a i (x i) * b i (e x i)) ^ 2 := by
        unfold U V
        rw [← prod_mul_distrib, ← prod_pow]
        apply prod_congr rfl
        intro i _
        rw [c.right_eq]
        exact tilted_pair _ _ _ _ _ _ _ (c.left_eq i x)
      rw [he, Real.sqrt_sq_eq_abs]
      exact le_abs_self _
    _ ≤ √(∑ x, U x) * √(∑ x, V (e x)) :=
      Real.sum_sqrt_mul_sqrt_le univ hu (fun x => hv (e x))
    _ ≤ √(∏ i, C i) * √(∏ i, C i) :=
      mul_le_mul (Real.sqrt_le_sqrt hU) (Real.sqrt_le_sqrt hV)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := Real.mul_self_sqrt (prod_nonneg fun i _ => hc i)

end
end PhasePrices.Transfer
