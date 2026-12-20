import DerivativeDecay.Frame
import DerivativeDecay.Differential

/-!
# The two basis changes and the Casimir identity

Regard a unitary representation as orthogonal on the underlying real
space. Include the scalar generator in the sum of squares. For each
generator the coefficients r expand the desired gradient in the sampled
gradients and the coefficients t expand its direction in the simplex.
-/

namespace DerivativeDecay

noncomputable section

open scoped RealInnerProductSpace

variable {X J E V Y K : Type*} [Fintype J] [Fintype Y] [Fintype K]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [AddCommGroup V] [Module ℝ V]

namespace Block

structure Casimir (S : K → E →ₗ[ℝ] E) (τ l : ℝ) : Prop where
  skew : ∀ i x y, ⟪S i x, y⟫ = -⟪x, S i y⟫
  squares : ∀ x, ∑ i, S i (S i x) = (-(τ ^ 2 + l ^ 2)) • x

variable {S : K → E →ₗ[ℝ] E} {τ l : ℝ}

theorem Casimir.identity (h : Casimir S τ l) (x : E) :
    ∑ i, ‖S i x‖ ^ 2 = (τ ^ 2 + l ^ 2) * ‖x‖ ^ 2 := by
  calc
    _ = -⟪x, ∑ i, S i (S i x)⟫ := by
      rw [inner_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ =>
        (real_inner_self_eq_norm_sq (S i x)).symm.trans (h.skew i x (S i x))
    _ = _ := by rw [h.squares, real_inner_smul_right, real_inner_self_eq_norm_sq]; ring

theorem Casimir.energy (h : Casimir S τ l) (x : E) :
    (|τ| + l) ^ 2 * ‖x‖ ^ 2 ≤ ∑ i, ‖(2 : ℝ) • S i x‖ ^ 2 := by
  simp only [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    mul_pow, ← Finset.mul_sum, h.identity]
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  nlinarith [sq_nonneg (|τ| - l), sq_abs τ, sq_nonneg τ, sq_nonneg l]

theorem coefficient_cost (r : J → ℝ) (t : Y → ℝ) {C W : ℝ}
    (hr : ∑ j, |r j| ≤ C) (ht : ∑ y, |t y| ≤ W) :
    (∑ j, ∑ y, |2 * r j * t y|) ≤ 2 * C * W := by
  simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    ← Finset.mul_sum, ← Finset.sum_mul]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hr (by norm_num)) ht
    (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
    (mul_nonneg (by norm_num) ((Finset.sum_nonneg (fun _ _ => abs_nonneg _)).trans hr))

/-- No term in the reconstruction cost is proportional to the number of
words in the transfer block. A sparse inverse for the gradients suffices. -/
def build_tests (T : Block X J E) (P : Set X)
    (anchor : X) (point : Y → X) (j₀ : J)
    (ha : anchor ∈ P) (hs : ∀ y, point y ∈ P)
    (hfix : ∀ y, T.M (point y) j₀ = T.M anchor j₀)
    (Z : V →ₗ[ℝ] V →ₗ[ℝ] E →ₗ[ℝ] E)
    (g : J → V) (δ : Y → V) (a b : K → V)
    (r : K → J → ℝ) (t : K → Y → ℝ) {C W : ℝ}
    (hr : ∀ i, ∑ j, |r i j| ≤ C) (ht : ∀ i, ∑ y, |t i y| ≤ W)
    (hg : ∀ i, a i = ∑ j, r i j • g j)
    (hd : ∀ i, b i = ∑ y, t i y • δ y)
    (h : Casimir (fun i => Z (a i) (b i)) τ l) :
    T.LinearTests P Y K V (|τ| + l) (2 * C * W) where
  anchor := anchor
  point := point
  base := j₀
  mem := ha
  inside := hs
  fixed := hfix
  displacement := δ
  derivative j := Z (g j)
  generators i := (2 : ℝ) • Z (a i) (b i)
  directions i j := (2 * r i j) • b i
  coefficients i j y := 2 * r i j * t i y
  expand i j := by
    rw [hd i, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => (mul_smul _ _ _).symm
  cost i := coefficient_cost _ _ (hr i) (ht i)
  recover i x := by
    rw [hg i]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      Finset.smul_sum, mul_smul]
  energy := h.energy

end Block

end
end DerivativeDecay
