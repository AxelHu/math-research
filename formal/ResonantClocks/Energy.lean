import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Expected squared energy loss of a bridge. The Hilbert vectors may be
functions; the isometries are not required to commute. The final estimate
uses a net word in ratios of two positive-weight actions.
-/

namespace ResonantClocks
open scoped RealInnerProductSpace

variable {I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def moves (A : I → E ≃ₗᵢ[ℝ] E) : List (I × I) → E → E
  | [], x => x
  | (i,j)::u, x => (A i).symm (A j (moves A u x))

variable [Fintype I]

theorem bridge_variance (p : I → ℝ) (A : I → E ≃ₗᵢ[ℝ] E) (x m : E)
    (hp : ∑ i, p i = 1) (hm : ∑ i, p i • A i x = m) :
    ∑ i, p i * ‖A i x - m‖ ^ 2 = ‖x‖ ^ 2 - ‖m‖ ^ 2 := by
  have hinner : ∑ i, p i * ⟪A i x,m⟫ = ‖m‖^2 := by
    simp only [← real_inner_smul_left, ← sum_inner, hm, real_inner_self_eq_norm_sq]
  calc
    _ = ∑ i, (p i * ‖x‖^2 - 2 * (p i * ⟪A i x,m⟫) + p i * ‖m‖^2) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [norm_sub_sq_real, (A i).norm_map]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hinner,
        ← Finset.sum_mul, ← Finset.sum_mul, hp]
      ring

theorem move_cost (p : I → ℝ) (A : I → E ≃ₗᵢ[ℝ] E) (x m : E)
    (hp : ∑ i, p i = 1) (hm : ∑ i, p i • A i x = m)
    {c : ℝ} (hc : 0 < c) (hmin : ∀ i, c ≤ p i) (w : List (I × I)) :
    ‖moves A w x - x‖ ≤ 2 * (w.length : ℝ) * Real.sqrt ((‖x‖^2 - ‖m‖^2) / c) := by
  have hd (i : I) : ‖A i x - m‖ ≤ Real.sqrt ((‖x‖^2 - ‖m‖^2) / c) := by
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ hc, mul_comm, ← bridge_variance p A x m hp hm]
    exact (mul_le_mul_of_nonneg_right (hmin i) (sq_nonneg _)).trans
      (Finset.single_le_sum (fun j _ =>
        mul_nonneg (hc.le.trans (hmin j)) (sq_nonneg ‖A j x - m‖)) (Finset.mem_univ i))
  induction w with
  | nil => simp [moves]
  | cons a w ih =>
      rcases a with ⟨i,j⟩
      rw [moves, ← (A i).norm_map, map_sub, LinearIsometryEquiv.apply_symm_apply]
      have h1 := norm_sub_le_norm_sub_add_norm_sub (A j (moves A w x)) (A j x) (A i x)
      rw [← map_sub, (A j).norm_map] at h1
      have h2 := norm_sub_le_norm_sub_add_norm_sub (A j x) m (A i x)
      rw [norm_sub_rev m] at h2
      rw [List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith [hd i,hd j]

theorem energy_from_net (p : I → ℝ) (A : I → E ≃ₗᵢ[ℝ] E) (x m y : E)
    (hp : ∑ i, p i = 1) (hm : ∑ i, p i • A i x = m)
    {c : ℝ} (hc : 0 < c) (hmin : ∀ i, c ≤ p i) (w : List (I × I))
    {e : ℝ} (hfar : ‖x‖ ≤ ‖y-x‖) (hnet : ‖y - moves A w x‖ ≤ e) :
    ‖x‖ ≤ e + 2 * (w.length : ℝ) * Real.sqrt ((‖x‖^2 - ‖m‖^2) / c) :=
  hfar.trans <| (norm_sub_le_norm_sub_add_norm_sub y (moves A w x) x).trans <|
    add_le_add hnet (move_cost p A x m hp hm hc hmin w)

end ResonantClocks
