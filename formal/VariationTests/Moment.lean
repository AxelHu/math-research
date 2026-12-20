import VariationTests.Innovation
import VariationTests.Bias

/-! A vector-valued second moment bound for a weighted digit table, before
division by the averaging length. The diagonal and the row bound are each
of order 1/b in the application, and there are O(J/b) blocks. -/

noncomputable section
namespace VariationTests
open Finset Real
open scoped InnerProductSpace

variable {Ω D Y E : Type*} [Fintype Ω] [Fintype D] [Fintype Y]
  [DecidableEq Y] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ} {w : Ω → ℝ} {y : ℕ → Ω → Y} {d : ℕ → Ω → D}

variable {B : Type*} [Fintype B] [DecidableEq B]
  {g : ℕ → B} {v : ℕ → Y → D → E} {K : ℕ → ℕ → ℝ} {L : ℝ}

theorem Refines.second_moment (h : Refines n y d) (win : Window n g v K L)
    (hn : 0 ≤ L) (hw : ∀ x, 0 ≤ w x) {u : D → ℝ}
    (hu : ∀ a, 0 < u a) (su : ∑ a, u a = 1)
    (zero : ∀ i < n, ∀ t, blend u (v i t) = 0) :
    (∑ x, w x * ‖∑ i ∈ range n, v i (y (i+1) x) (d i x)‖ ^ 2) ≤
      2 * n * L * (∑ x, w x) + 8 * Fintype.card B * L * price n w y d u := by
  let M := residual w y d u v
  let A := fun (i : ℕ) (x : Ω) => guess w (y (i+1)) (d i) u (v i) (y (i+1) x)
  have hpoint (x : Ω) :
      w x * ‖∑ i ∈ range n, v i (y (i+1) x) (d i x)‖^2 ≤
      2 * (w x * ‖∑ i ∈ range n, M i x‖^2) +
      2 * (w x * ‖∑ i ∈ range n, A i x‖^2) := by
    have hd :
        (∑ i ∈ range n, v i (y (i+1) x) (d i x)) =
        (∑ i ∈ range n, M i x) + ∑ i ∈ range n, A i x := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => (sub_add_cancel _ _).symm
    rw [hd]
    have haux (a b : E) : ‖a + b‖^2 ≤ 2 * ‖a‖^2 + 2 * ‖b‖^2 := by
      have hp := sq_nonneg ‖a - b‖
      rw [norm_sub_sq_real] at hp
      rw [norm_add_sq_real]
      linarith
    exact (mul_le_mul_of_nonneg_left (haux _ _) (hw x)).trans (le_of_eq (by ring))
  have hi := h.innovation hw u v L win.diag
  have hp := h.predictable win hn hw hu su zero
  refine (sum_le_sum (s := univ) (fun x _ => hpoint x)).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 2))).trans ?_
  exact le_of_eq (by ring)

end VariationTests
