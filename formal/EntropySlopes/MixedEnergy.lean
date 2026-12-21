import EntropySlopes.Energy

/-!
# Mixed convolution and square roots of energy

The identity behind the mixed estimate only permutes a quadruple
of summation variables. The estimate holds for real signed functions.
-/

open Finset

noncomputable section

namespace EntropySlopes

section Push

variable {α β : Type*} [DecidableEq β]

/-- Discrete pushforward of a weight, on the specified set of atoms. -/
def push (p : α → ℝ) (U : Finset α) (f : α → β) (y : β) :=
  mass p (U.filter fun i => f i = y)

theorem push_pair (U : Finset α) (p q : α → ℝ) (f : α → β) :
    ∑ z ∈ U.image f, push p U f z * push q U f z =
    ∑ x ∈ U, ∑ y ∈ U, if f x = f y then p x * q y else 0 := by
  have hs := sum_fiberwise_of_maps_to (s := U) (g := f)
    (fun _ h => mem_image_of_mem f h) (fun x => p x * push q U f (f x))
  calc
    _ = ∑ x ∈ U, p x * push q U f (f x) := by
      rw [← hs]
      apply sum_congr rfl
      intro z _
      rw [push, mass, sum_mul]
      apply sum_congr rfl
      intro x hx
      rw [(mem_filter.mp hx).2]
    _ = _ := by
      apply sum_congr rfl
      intro x _
      rw [push, mass, sum_filter, mul_sum]
      apply sum_congr rfl
      intro y _
      simp only [mul_ite, mul_zero, eq_comm (a := f y)]

end Push

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Difference distribution of the two copies of a weight. -/
def autocorr (U : Finset G) (p : G → ℝ) :=
  push (fun z : G × G => p z.1 * p z.2) (U ×ˢ U) (fun z => z.1 - z.2)

theorem mixed_identity (U : Finset G) (p q : G → ℝ) :
    ∑ z ∈ sums U, conv U p q z ^ 2 =
    ∑ z ∈ differences U, autocorr U p z * autocorr U q z := by
  let a (z : G × G) := p z.1 * q z.2
  let b (z : G × G) := p z.1 * p z.2
  let c (z : G × G) := q z.1 * q z.2
  let add (z : G × G) := z.1 + z.2
  let sub (z : G × G) := z.1 - z.2
  simp only [sq]
  refine (push_pair (U ×ˢ U) a a add).trans (Eq.trans ?_ (push_pair (U ×ˢ U) b c sub).symm)
  simp only [sum_product, a, b, c, add, sub]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  apply sum_congr rfl
  intro y _
  simp only [sub_eq_sub_iff_add_eq_add, add_comm w z]
  split <;> ring

theorem energy_correlation (U : Finset G) (p : G → ℝ) :
    energy U p = ∑ z ∈ differences U, autocorr U p z ^ 2 := by
  rw [energy, mixed_identity]
  simp only [sq]

theorem energy_mixed (U : Finset G) (p q : G → ℝ) :
    (∑ z ∈ sums U, conv U p q z ^ 2)^2 ≤ energy U p * energy U q := by
  rw [mixed_identity, energy_correlation, energy_correlation U q]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

end EntropySlopes
