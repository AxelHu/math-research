import SharpChain.Graph
import SharpChain.Threshold

noncomputable section

namespace SharpChain

open scoped Classical

/-- Radius of the interval associated to a cut with cardinality n. -/
def radius (n : ℕ) : ℝ := min (7/50) (n : ℝ)⁻¹

theorem radius_nonneg (n : ℕ) : 0 ≤ radius n :=
  le_min (by norm_num) (inv_nonneg.mpr (Nat.cast_nonneg n))

theorem radius_small (n : ℕ) : radius n ≤ 7/50 := min_le_left _ _

theorem radius_mul (n : ℕ) : (n : ℝ) * radius n ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn]
  calc
    _ ≤ (n : ℝ) * (n : ℝ)⁻¹ := mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg n)
    _ = 1 := mul_inv_cancel₀ (by exact_mod_cast hn)

/-- Inner product of two counting profiles. No division convention is needed for empty cuts. -/
def kernel (n m : ℕ) : ℝ := (n : ℝ) * m * min (radius n) (radius m)

theorem kernel_comm (n m : ℕ) : kernel n m = kernel m n := by
  unfold kernel
  rw [mul_comm (n : ℝ), min_comm]

theorem kernel_le (n m : ℕ) : kernel n m ≤ min (n : ℝ) m := by
  have h : ∀ a b : ℕ, kernel a b ≤ (a : ℝ) := by
    intro a b
    unfold kernel
    rw [mul_assoc]
    have h' := (mul_le_mul_of_nonneg_left (min_le_right (radius a) (radius b))
      (Nat.cast_nonneg b)).trans (radius_mul b)
    exact mul_le_of_le_one_right (Nat.cast_nonneg a) h'
  exact le_min (h n m) (by rw [kernel_comm]; exact h m n)

theorem kernel_value {n m : ℕ} (hn : 0 < n) (hm : n ≤ m) :
    kernel n m = min ((n : ℝ) * m * (7/50)) n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hm' : (n : ℝ) ≤ m := by exact_mod_cast hm
  have hnm : radius m ≤ radius n :=
    min_le_min_left _ (by simpa only [one_div] using one_div_le_one_div_of_le hn' hm')
  unfold kernel
  rw [min_eq_right hnm, radius, mul_min_of_nonneg _ _ (mul_nonneg hn'.le (hn'.le.trans hm')),
    mul_assoc _ _ ((m : ℝ)⁻¹), mul_inv_cancel₀ (hn'.trans_le hm').ne', mul_one]

variable {X Y : Type*} [Fintype X] [Fintype Y] {R : X → Y → Prop}

theorem FourFree.deficit (h : FourFree R) (n m : ℕ) (hn : Fintype.card X = n + 1)
    (hm : Fintype.card Y = m + 1) (hnm : n ≤ m) :
    89/100 * n * m - kernel n m ≤ (missingCount R : ℝ) := by
  by_cases hn0 : n = 0
  · simp [hn0, kernel]
  have he := h.quadratic
  rw [hn, hm] at he
  have ha := edge_estimates (by omega : 2 ≤ n + 1) (by omega : n + 1 ≤ m + 1) he
  have hb : (edgeCount R : ℝ) + missingCount R =
      (Fintype.card X : ℝ) * Fintype.card Y := by exact_mod_cast count_complement R
  rw [hn, hm] at hb
  simp only [Nat.cast_add, Nat.cast_one] at ha hb
  rw [kernel_value (Nat.pos_of_ne_zero hn0) hnm]
  rcases le_total ((n : ℝ) * m * (7 / 50)) n with h' | h'
  · rw [min_eq_left h']
    linarith only [ha.1, hb]
  · rw [min_eq_right h']
    linarith only [ha.2.1, hb]

theorem FourFree.kernel_bound (h : FourFree R) (n m : ℕ) (hn : Fintype.card X = n + 1)
    (hm : Fintype.card Y = m + 1) :
    89/100 * n * m - kernel n m ≤ (missingCount R : ℝ) := by
  rcases le_total n m with l|l
  · exact h.deficit n m hn hm l
  · have h' := h.flip.deficit m n hm hn l
    have e : missingCount (fun y x => R x y) = missingCount R := by
      unfold missingCount outsideCount
      rw [Finset.sum_comm]
    rw [e, kernel_comm] at h'
    linarith only [h']

/-- Integrated below over the two thresholds. The count on the right includes all
old nonedges and all old non-light vertices. -/
theorem threshold_edges {α : Type*} [PartialOrder α] {V K : Finset α}
    {r : α → ℕ} (W : ∀ x ∈ V, Window K x)
    (hK : LinearSet K) (hr : RectRank r) (i : ℕ) (a b : ℝ) (w : α → ℝ) :
    let n := (slice V r w i a).card
    let m := (slice V r w (i+1) b).card
    89/100 * n * m - kernel n m ≤
      (missingCount (sliceEdge V r w i a b) : ℝ) +
      (outsideCount (sliceLow V r w i a b W) + (outsideCount (sliceHigh V r w i a b W) : ℝ)) := by
  have h := threshold_augmentation W hK hr i a b w
  have h' := h.1.kernel_bound (slice V r w i a).card (slice V r w (i+1) b).card
    (by simp) (by simp)
  rw [h.2, Nat.cast_add, Nat.cast_add] at h'
  exact h'

end SharpChain
