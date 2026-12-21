import TrigonometricGaps.Grid

/-!
# Real-variable facts for the terminal polynomial

The numerator is one minus a cosine measured from the left endpoint.
Its zeros on the closed interval are exactly the specified nodes.
-/

noncomputable section
open Real Set

namespace TrigonometricGaps.Grid.Seed

variable {N k j : ℕ}

theorem length_pos (N k : ℕ) : 0 < (len N k : ℝ) := by
  exact_mod_cast len_pos N k

theorem angle_pos (N k j : ℕ) : 0 < angle N k j := by
  have hL := length_pos N k
  unfold angle
  positivity

theorem angle_add_radius (h : k < N) : angle N k k + radius N k = π := by
  have hL := length_pos N k
  have he : (len N k : ℝ) = 2 * (k : ℝ) + 1 + ↑(N - k) := by
    exact_mod_cast (show len N k = 2 * k + 1 + (N - k) by unfold len; omega)
  unfold angle radius
  rw [← add_div, div_eq_iff hL.ne', he]
  ring

theorem angle_mono (N k : ℕ) : StrictMono (angle N k) := by
  intro i j hij
  have hij' : (i : ℝ) < j := by exact_mod_cast hij
  unfold angle
  exact div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_right (by linarith) pi_pos) (length_pos N k)

theorem angle_lt (h : k < N) (hj : j ≤ k) : angle N k j < π := by
  have hle := (angle_mono N k).monotone hj
  linarith only [hle, angle_add_radius h, radius_pos h]

theorem denom_pos (h : k < N) {x : ℝ} (hx : x ∈ Ioo (-radius N k) (radius N k)) :
    0 < denom N k x := by
  apply Finset.prod_pos
  intro j hj
  have hle := (angle_mono N k).monotone (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  have hx' : |x| < π - angle N k j := by
    have hxabs := abs_lt.mpr hx
    linarith only [hle, hxabs, angle_add_radius h]
  have ht : π - angle N k j < π := sub_lt_self _ (angle_pos N k j)
  have hc := strictAntiOn_cos
    (show |x| ∈ Icc (0 : ℝ) π from ⟨abs_nonneg _, (hx'.trans ht).le⟩)
    (show π - angle N k j ∈ Icc (0 : ℝ) π from
      ⟨(abs_nonneg x).trans hx'.le, ht.le⟩) hx'
  rw [cos_abs, cos_pi_sub] at hc
  exact neg_lt_iff_pos_add.mp hc

theorem sign_sq (N k : ℕ) : sign N k ^ 2 = 1 := by
  unfold sign
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

theorem num_shift (h : k < N) (x : ℝ) :
    1 + sign N k * cos ((len N k : ℝ) * x) =
      1 - cos ((len N k : ℝ) * x + ((N - k : ℕ) : ℝ) * π) := by
  have hs : sign N k = -(-1 : ℝ) ^ (N - k) := by
    unfold sign
    rw [show len N k = (N - k) + 2 * k + 1 by unfold len; omega,
      pow_succ, pow_add, pow_mul]
    norm_num
  rw [cos_add, cos_nat_mul_pi, sin_nat_mul_pi, hs]
  ring

theorem num_nonneg (h : k < N) (x : ℝ) :
    0 ≤ 1 + sign N k * cos ((len N k : ℝ) * x) := by
  rw [num_shift h]
  exact sub_nonneg.mpr (cos_le_one _)

theorem len_radius (N k : ℕ) :
    (len N k : ℝ) * radius N k = ((N - k : ℕ) : ℝ) * π := by
  unfold radius
  exact mul_div_cancel₀ _ (length_pos N k).ne'

theorem node_iff (N k l : ℕ) (x : ℝ) : x = node N k l ↔
    (l : ℝ) * (2 * π) = (len N k : ℝ) * x + ((N - k : ℕ) : ℝ) * π := by
  rw [← len_radius]
  unfold node
  rw [neg_add_eq_sub, eq_sub_iff_add_eq, eq_div_iff (length_pos N k).ne']
  constructor <;> intro h <;> linarith

theorem num_zero_iff (h : k < N) {x : ℝ} (hx : x ∈ Icc (-radius N k) (radius N k)) :
    1 + sign N k * cos ((len N k : ℝ) * x) = 0 ↔ atNode N k x := by
  rw [num_shift h, sub_eq_zero, eq_comm, cos_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    have hL := length_pos N k
    have hπ : 0 < 2 * π := by positivity
    have hl : 0 ≤ (n : ℝ) := by
      apply (mul_le_mul_iff_left₀ hπ).mp
      rw [zero_mul, hn, ← len_radius]
      rw [← mul_add]
      exact mul_nonneg hL.le (neg_le_iff_add_nonneg.mp hx.1)
    have hu : (n : ℝ) ≤ ((N - k : ℕ) : ℝ) := by
      apply (mul_le_mul_iff_left₀ hπ).mp
      rw [hn]
      linarith only [mul_le_mul_of_nonneg_left hx.2 hL.le, len_radius N k]
    have hn₀ : 0 ≤ n := by exact_mod_cast hl
    have hn₁ : (n.toNat : ℝ) = n := by exact_mod_cast Int.toNat_of_nonneg hn₀
    refine ⟨n.toNat, ?_, (node_iff _ _ _ _).mpr ?_⟩
    · rw [← hn₁] at hu
      exact_mod_cast hu
    · rw [hn₁, hn]
  · rintro ⟨l, _, hl⟩
    exact ⟨l, by rw [Int.cast_natCast]; exact (node_iff _ _ _ _).mp hl⟩

theorem interior_of_not_node (N k : ℕ) {x : ℝ}
    (hx : x ∈ Icc (-radius N k) (radius N k)) (hn : ¬atNode N k x) :
    x ∈ Ioo (-radius N k) (radius N k) := by
  refine ⟨lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_⟩
  · intro he
    exact hn ⟨0, Nat.zero_le _, he.symm.trans (node_zero _ _).symm⟩
  · intro he
    refine hn ⟨N - k, le_rfl, (node_iff _ _ _ _).mpr ?_⟩
    rw [he, len_radius]
    ring

end TrigonometricGaps.Grid.Seed
