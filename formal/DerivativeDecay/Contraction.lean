import DerivativeDecay.Alignment
import DerivativeDecay.Damping

/-!
# From one local loss to a global contraction

Each row below is a parent cylinder. The finite observations in it
are the representatives of its children. Relative isometries are
tested against one fixed representative in each parent.
-/

namespace DerivativeDecay

noncomputable section

open scoped RealInnerProductSpace

variable {J E : Type*} [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {I X : Type*} [Fintype I] [Fintype X]

/-- A loss at one observation in every parent contracts the full energy.
The observation masses need only be a lower fraction of their parent mass. -/
theorem finite_contraction
    (p H : I → X → ℝ) (r : I → X → Row J E) (x : I → X)
    {δ a η b C : ℝ}
    (P : ∀ i y, Comparison (r i (x i)) (r i y) δ)
    (hd : 0 ≤ δ) (ha : 0 ≤ a) (he : η ∈ Set.Icc 0 (1 / 2))
    (hb : b ∈ Set.Icc 0 1) (hc : 1 ≤ C)
    (hcell : ∀ i y, 0 ≤ p i y)
    (hfloor : ∀ i y, b * (∑ z, p i z) ≤ p i y)
    (hh : ∀ i y, 0 ≤ H i y) (hcomp : ∀ i y z, H i y ≤ C * H i z)
    (hp : ∀ i y j, 2 * η ≤ (r i y).p j * a ^ 2)
    (htest : ∀ i (q : E), 1 / 2 ≤ ‖q‖ → ‖q‖ ≤ 1 →
      ∃ y j k, 4 * a + 4 * δ * (1 + a) < ‖(P i y).U j q - (P i y).U k q‖) :
    (∑ i, ∑ y, p i y * (H i y * ‖(r i y).mean‖) ^ 2) ≤
      (1 - η * (2 - η) * b / C ^ 2) * ∑ i, ∑ y, p i y * H i y ^ 2 := by
  classical
  choose y hy using fun i =>
    loss_on_parent (r i) (x i) (P i) hd ha he.2 (hp i) (htest i)
  let S : I → Finset X := fun i => {y i}
  have hmass : ∀ i, b * (∑ z, p i z) ≤ ∑ z ∈ S i, p i z := by
    intro i
    simpa only [S, Finset.sum_singleton] using hfloor i (y i)
  have hη : η ∈ Set.Icc 0 1 := ⟨he.1, by linarith [he.2]⟩
  refine le_trans ?_ (Damping.finite_partition_damping p H S hcell hh hb hη hc hmass hcomp)
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun z _ => ?_
  apply mul_le_mul_of_nonneg_left _ (hcell i z)
  apply pow_le_pow_left₀ (mul_nonneg (hh i z) (norm_nonneg _)) _ 2
  by_cases h : z ∈ S i
  · rw [if_pos h, mul_comm (1 - η)]
    have hz : z = y i := Finset.mem_singleton.mp h
    exact mul_le_mul_of_nonneg_left (hz.symm ▸ hy i) (hh i z)
  · rw [if_neg h]
    exact mul_le_of_le_one_right (hh i z) (r i z).mean_norm_le_one

theorem iterate_energy (S : ℕ → ℝ) {rate : ℝ} (hrate : 0 ≤ rate)
    (hstep : ∀ n, S (n+1) ≤ rate * S n) (n : ℕ) :
    S n ≤ rate ^ n * S 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    exact (hstep n).trans (mul_le_mul_of_nonneg_left ih hrate)

end
end DerivativeDecay
