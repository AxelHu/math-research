import SharpChain.SeparatorPath
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Convert the edge-cost inequality to the form used by level_energy. -/

noncomputable section
namespace SharpChain.Separation

variable {d : ℕ}

private theorem sum_left (hd : 1 ≤ d) (f : ℕ → ℝ) (h : f 0 = 0) :
    ∑ i ∈ Finset.range d, f i = ∑ i ∈ Finset.range (d-1), f (i+1) := by
  have he := Finset.sum_range_succ' f (d-1)
  rw [Nat.sub_add_cancel hd, h, add_zero] at he
  exact he

private theorem sum_right (hd : 1 ≤ d) (f : ℕ → ℝ) (h : f d = 0) :
    ∑ i ∈ Finset.range d, f (i+1) = ∑ i ∈ Finset.range (d-1), f (i+1) := by
  have he := Finset.sum_range_succ (fun i => f (i+1)) (d-1)
  simp only [Nat.sub_add_cancel hd, h, add_zero] at he
  exact he

private theorem sum_pair (hd : 2 ≤ d) {x : ℕ → ℝ} (h0 : x 0 = 0) (hx : x d = 0) :
    ∑ i ∈ Finset.range d, x i * x (i+1) =
      ∑ i ∈ Finset.range (d-2), x (i+1) * x (i+2) := by
  let f := fun i => x i * x (i+1)
  have hf : f (d-1) = 0 := by simp [f, Nat.sub_add_cancel (show 1 ≤ d by omega), hx]
  have h1 := sum_left (d := d) (by omega) f (by simp [f,h0])
  have h2 := sum_right (d := d-1) (by omega) f hf
  exact h1.trans h2

theorem sum_cost (hd : 2 ≤ d) {x m : ℕ → ℝ} (h0 : x 0 = 0) (hx : x d = 0)
    (k0 : m 0 = 0) (km : m d = 0) :
    ∑ i ∈ Finset.range d, edgeCost x m i =
      (d : ℝ)/2 + (∑ i ∈ Finset.range (d-1), (x (i+1)^2 + m (i+1)^2)) -
        2 * (∑ i ∈ Finset.range (d-1), x (i+1)) +
        3/2 * ∑ i ∈ Finset.range (d-2), x (i+1) * x (i+2) := by
  let f := fun i => x i ^ 2 + m i ^ 2 - 2 * x i
  have aux (i : ℕ) : edgeCost x m i =
      1/2 + 1/2 * f i + 1/2 * f (i+1) + 3/2 * (x i * x (i+1)) := by
    unfold edgeCost cost f
    ring
  have h1 := sum_left (d := d) (by omega) f (by simp [f,h0,k0])
  have h2 := sum_right (d := d) (by omega) f (by simp [f,hx,km])
  have h3 : ∑ i ∈ Finset.range (d-1), f (i+1) =
      (∑ i ∈ Finset.range (d-1), (x (i+1)^2+m (i+1)^2)) -
         2 * (∑ i ∈ Finset.range (d-1), x (i+1)) := by
    simp only [f, Finset.sum_sub_distrib, Finset.mul_sum]
  simp only [aux, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, h1, h2, h3, sum_pair hd h0 hx]
  ring

end SharpChain.Separation
