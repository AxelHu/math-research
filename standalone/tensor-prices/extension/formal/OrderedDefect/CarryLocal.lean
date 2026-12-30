module

public import OrderedDefect.Carry

@[expose] public section

/-!
# Local decomposition of the total carry

At a fixed offset b, each column tracks the sum of its observed high
digits over the coordinates processed so far, plus a·b. The same kernel
as in the word obstruction supplies the update for each new coordinate.
The local functions may depend on b and on the finite coordinate set.
-/

namespace OrderedPhases.Defect

open Finset

variable {p : ℕ} [Fact p.Prime] {X D I N : Type*} [Fintype I]

lemma next_digit (y : ZMod p) (s : ℕ) :
    (((y.val+s)/p : ℕ) : ZMod p) =
      (carry y (s : ZMod p) : ZMod p) + ((s/p : ℕ) : ZMod p) := by
  have h : (y.val+s)/p = (y.val+s%p)/p + s/p := by
    rw [← Nat.add_mul_div_left _ _ (Fact.out : p.Prime).pos, Nat.add_assoc, Nat.mod_add_div]
  rw [h, carry, ZMod.val_natCast, Nat.cast_add, Int.cast_natCast]

lemma split_carry (f g u : I → ZMod p) (y z : ZMod p) (hy : y = ∑ i, f i) :
    (carry y z : ZMod p) = ∑ j : I × ZMod p,
      -(f j.1 * kernel j.2 (g j.1 + j.2*y) (u j.1 + j.2*z)) := by
  rw [carry_kernel, Fintype.sum_prod_type]
  simp only [sum_neg_distrib, ← mul_sum, sum_kernel, mul_neg, neg_neg, ← sum_mul, ← hy]

/-- The contribution of coordinate n to the function for a single column. -/
def increment (s : Finset N) (n : N) (a b : ZMod p)
    (u v : D → ZMod p) (z : N → D) : ZMod p :=
  -(u (z n) * kernel a (v (z n)) ((∑ t ∈ s, v (z t)) + a*b))

lemma increment_eval (s : Finset N) (n : N) (a b : ZMod p)
    (u v : D → ZMod p) (L : X → D) (f g τ : X → ZMod p)
    (hu : ∀ x, u (L x) = f x) (hv : ∀ x, v (L x) = g x + a*τ x) (x : N → X) :
    increment s n a b u v (L ∘ x) =
      -(f (x n) * kernel a (g (x n) + a*τ (x n))
        ((∑ t ∈ s, g (x t)) + a*((∑ t ∈ s, τ (x t)) + b))) := by
  simp only [increment, Function.comp_apply, hu, hv, sum_add_distrib, ← mul_sum,
    mul_add, add_assoc]

lemma carry_local_on (s : Finset N) (b : ZMod p)
    (f g : I → X → ZMod p) (τ : X → ZMod p) (L : (I × ZMod p) → X → D)
    (hs : ∀ x, τ x = ∑ i, f i x)
    (hf : ∀ i a, ∃ u : D → ZMod p, ∀ x, u (L (i,a) x) = f i x)
    (hg : ∀ i a, ∃ u : D → ZMod p, ∀ x, u (L (i,a) x) = g i x + a * τ x) :
    ∃ C : (I × ZMod p) → (N → D) → ZMod p, ∀ x : N → X,
      ((((∑ t ∈ s, (τ (x t)).val) + b.val) / p : ℕ) : ZMod p) =
        ∑ j, C j (L j ∘ x) := by
  classical
  choose u hu using hf
  choose v hv using hg
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ _ => 0, fun x => ?_⟩
    simp [Nat.div_eq_of_lt b.val_lt]
  | @insert n s hn ih =>
    obtain ⟨C, hC⟩ := ih
    refine ⟨fun j z => increment s n j.2 b (u j.1 j.2) (v j.1 j.2) z + C j z, fun x => ?_⟩
    rw [sum_insert hn, Nat.add_assoc, next_digit, hC, sum_add_distrib]
    congr 1
    simp only [Nat.cast_add, Nat.cast_sum, ZMod.natCast_zmod_val]
    rw [split_carry (fun i => f i (x n)) (fun i => g i (x n))
      (fun i => ∑ t ∈ s, g i (x t)) _ _ (hs (x n))]
    refine sum_congr rfl fun ⟨i,a⟩ _ => ?_
    exact (increment_eval s n a b (u i a) (v i a) (L (i,a)) (f i) (g i) τ
      (hu i a) (hv i a) x).symm

/-- The total carry modulo p is a sum of functions of single columns,
    for every finite tensor power and every low-digit offset. -/
theorem carry_local [Fintype N] (b : ZMod p)
    (f g : I → X → ZMod p) (τ : X → ZMod p) (L : (I × ZMod p) → X → D)
    (hs : ∀ x, τ x = ∑ i, f i x)
    (hf : ∀ i a, ∃ u : D → ZMod p, ∀ x, u (L (i,a) x) = f i x)
    (hg : ∀ i a, ∃ u : D → ZMod p, ∀ x, u (L (i,a) x) = g i x + a * τ x) :
    ∃ C : (I × ZMod p) → (N → D) → ZMod p, ∀ x : N → X,
      ((((∑ t, (τ (x t)).val) + b.val) / p : ℕ) : ZMod p) =
        ∑ j, C j (L j ∘ x) :=
  carry_local_on univ b f g τ L hs hf hg

end OrderedPhases.Defect
