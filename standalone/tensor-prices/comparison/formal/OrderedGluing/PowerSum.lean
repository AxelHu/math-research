module

public import OrderedGluing.CyclicDecay

@[expose] public section

/-!
# The variance of consecutive powers on the unit circle

The exact second moment of i-j gives the sharp infinitesimal
constant. We use the elementary bound |z^k-1| ≤ k |z-1|.
-/

noncomputable section
open scoped ComplexConjugate
namespace OrderedPhases.Power.Residues

def geometric (n : ℕ) (z : Circle) : ℂ := ∑ i ∈ Finset.range n, (z : ℂ)^i

theorem chord_power (n : ℕ) (z : Circle) :
    chord (z^n) = ‖geometric n z‖ * chord z := by
  rw [chord, Circle.coe_pow, ← geom_sum_mul, norm_mul]
  rfl

theorem geometric_le (n : ℕ) (z : Circle) : ‖geometric n z‖ ≤ n := by
  refine (norm_sum_le _ _).trans ?_
  simp [norm_pow]

private theorem diff_le (z : Circle) (i j : ℕ) (h : j ≤ i) :
    ‖(z:ℂ)^i - (z:ℂ)^j‖^2 ≤ ((i:ℝ)-j)^2 * chord z ^ 2 := by
  have he : (z:ℂ)^i - (z:ℂ)^j = ((z:ℂ)^(i-j) - 1)*(z:ℂ)^j := by
    rw [sub_mul, one_mul, ← pow_add, Nat.sub_add_cancel h]
  have hd : ‖(z:ℂ)^(i-j) - 1‖ = chord (z^(i-j)) := by rw [chord, Circle.coe_pow]
  rw [he, norm_mul, norm_pow, Circle.norm_coe, one_pow, mul_one, hd, chord_power, mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [← Nat.cast_sub h]
  exact pow_le_pow_left₀ (norm_nonneg _) (geometric_le _ _) _

private theorem diff_sq (z : Circle) (i j : ℕ) :
    2 - 2 * ((z:ℂ)^i * conj ((z:ℂ)^j)).re ≤ ((i:ℝ)-j)^2 * chord z ^ 2 := by
  have hd : ‖(z:ℂ)^i - (z:ℂ)^j‖^2 ≤ ((i:ℝ)-j)^2 * chord z ^ 2 := by
    rcases le_total i j with he | he
    · rw [norm_sub_rev, sub_sq_comm]
      exact diff_le z j i he
    exact diff_le z i j he
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hd
  simp only [norm_pow, Circle.norm_coe, one_pow] at hd
  linarith

private theorem one_sum (n : ℕ) :
    (∑ i ∈ Finset.range n, (i:ℝ)) = n * (n-1:ℝ) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private theorem distances (n : ℕ) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ((i:ℝ)-j)^2) =
      (n:ℝ)^2*((n:ℝ)^2-1)/6 := by
  have hs := second_sum n
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, one_sum] at hs
  simp only [sub_sq]
  simp only [sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, one_sum]
  linear_combination -2 * (n:ℝ) * hs

theorem geometric_lower (n : ℕ) (z : Circle) :
    (n:ℝ)^2 - ‖geometric n z‖^2 ≤
      (n:ℝ)^2 * ((n:ℝ)^2-1)/12 * chord z ^ 2 := by
  have h := Finset.sum_le_sum (s := Finset.range n) (fun i _ =>
    Finset.sum_le_sum (s := Finset.range n) (fun j _ => diff_sq z i j))
  simp only [← Finset.sum_mul, distances, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, ← Complex.re_sum, ← map_sum] at h
  change (n:ℝ) * n * 2 - 2 * (geometric n z * conj (geometric n z)).re ≤ _ at h
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq] at h
  linarith

end OrderedPhases.Power.Residues
