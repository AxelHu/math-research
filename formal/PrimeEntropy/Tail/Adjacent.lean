import PrimeEntropy.Tail.Marginal

/-!
# Entropy of adjacent pairs

Splitting the mass at the head of a list gives the entropy of the head
and the entire remaining mass. Keeping only the next entry gives a lower
bound. On the last four entries we keep the exact extra contribution of
four equal masses at the minimum weight.
-/

noncomputable section
open Finset Real

namespace PrimeEntropy.Tail

/-- Homogeneous entropy of a pair, including zero masses. -/
def pairEntropy (x y : ℝ) : ℝ :=
  negMulLog x + negMulLog y - negMulLog (x + y)

private def two (x y : ℝ) (i : Bool) : ℝ := if i then x else y

private theorem two_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∀ i, 0 ≤ two x y i := by
  intro i
  cases i
  · exact hy
  · exact hx

private theorem Φ_two (x y : ℝ) : Φ (two x y) = pairEntropy x y := by
  simp only [Φ, Fintype.sum_bool, two, if_true, Bool.false_eq_true, if_false, pairEntropy]

theorem pairEntropy_mono {x y X Y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxX : x ≤ X) (hyY : y ≤ Y) : pairEntropy x y ≤ pairEntropy X Y := by
  rw [← Φ_two, ← Φ_two]
  exact Φ_mono (two_nonneg hx hy) (by intro i; cases i; exact hyY; exact hxX)

private theorem pair_superadd {x y u v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    pairEntropy x y + pairEntropy u v ≤ pairEntropy (x + u) (y + v) := by
  have h := J_nonneg (two_nonneg hx hy) (two_nonneg hu hv) zero_lt_one zero_lt_one
  have he : blend 1 1 (two x y) (two u v) = two (x + u) (y + v) := by
    funext i
    cases i <;> simp [two, blend]
  rw [J, he, Φ_two, Φ_two, Φ_two, one_mul, one_mul] at h
  linarith only [h]

theorem pairEntropy_diag (x : ℝ) : pairEntropy x x = 2 * x * log 2 := by
  rw [pairEntropy, ← two_mul x, negMulLog_mul]
  change negMulLog x + negMulLog x - (x * (-2 * log 2) + 2 * negMulLog x) = _
  ring

/-- Transferring the increment to the first coordinate of another pair. -/
private theorem pair_diff (x y z : ℝ) :
    pairEntropy x (y + z) - pairEntropy x y =
      pairEntropy (x + y) z - pairEntropy y z := by
  simp only [pairEntropy, add_assoc]
  ring

/-- The gain from adding at least `t` to the second coordinate is least
at the diagonal pair `(w,w)` when `x ≥ y ≥ w`. -/
private theorem pair_gain {x y z w t : ℝ} (hw : 0 ≤ w) (hwy : w ≤ y) (hyx : y ≤ x)
    (ht : 0 ≤ t) (htz : t ≤ z) :
    pairEntropy w (w + t) - pairEntropy w w ≤
      pairEntropy x (y + z) - pairEntropy x y := by
  have hy := hw.trans hwy
  have hx := hy.trans hyx
  have hgap := sub_nonneg.mpr hwy
  calc
    _ ≤ pairEntropy y (y + t) - pairEntropy y y := by
      have h := pair_superadd hw (add_nonneg hw ht) hgap hgap
      rw [add_sub_cancel, show w + t + (y - w) = y + t by ring, pairEntropy_diag (y-w)] at h
      rw [pairEntropy_diag w, pairEntropy_diag y]
      linarith only [h]
    _ ≤ pairEntropy x (y + t) - pairEntropy x y := by
      rw [pair_diff, pair_diff]
      exact sub_le_sub_right (pairEntropy_mono (add_nonneg hy hy) ht
        (add_le_add_left hyx _) le_rfl) _
    _ ≤ _ := sub_le_sub_right
      (pairEntropy_mono hx (add_nonneg hy ht) le_rfl (add_le_add_right htz _)) _

private theorem gain_four (w : ℝ) :
    (pairEntropy w (w + (w + w)) - pairEntropy w w) +
      (pairEntropy w (w + w) - pairEntropy w w) = 2 * w * log 2 := by
  have h := pairEntropy_diag w
  have h' := pairEntropy_diag (w + w)
  unfold pairEntropy at *
  simp only [add_assoc] at h' ⊢
  linarith only [h, h']

private theorem last_four {x y z w : ℝ} (hw : 0 ≤ w) (hwz : w ≤ z) (hzy : z ≤ y)
    (hyx : y ≤ x) :
    pairEntropy x y + pairEntropy y z + pairEntropy z w + 2 * w * log 2 ≤
      negMulLog x + negMulLog y + negMulLog z + negMulLog w -
        negMulLog (x + y + z + w) := by
  have h₁ := pair_gain hw (hwz.trans hzy) hyx (add_nonneg hw hw) (add_le_add_left hwz w)
  have h₂ := pair_gain hw hwz hzy hw le_rfl
  have h := (gain_four w).symm.trans_le (add_le_add h₁ h₂)
  unfold pairEntropy at *
  simp only [add_assoc] at h ⊢
  linarith only [h]

private theorem chain (k : ℕ) (m : ℕ → ℝ) (hp : ∀ i < k + 4, 0 ≤ m i)
    (hm : AntitoneOn m (Set.Iio (k + 4))) :
    (∑ i ∈ range (k + 3), pairEntropy (m i) (m (i+1))) + 2 * m (k + 3) * log 2 ≤
      (∑ i ∈ range (k + 4), negMulLog (m i)) - negMulLog (∑ i ∈ range (k + 4), m i) := by
  induction k generalizing m with
  | zero =>
    have he (i : ℕ) (hi : i < 3) : m (i + 1) ≤ m i :=
      hm (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr (by omega)) (Nat.le_succ i)
    simpa [sum_range_succ] using
      last_four (hp 3 (by decide)) (he 2 (by decide)) (he 1 (by decide)) (he 0 (by decide))
  | succ k ih =>
    let f := fun i => m (i + 1)
    have hf (i : ℕ) (hi : i < k + 4) : 0 ≤ f i := hp (i+1) (by omega)
    have hmono : AntitoneOn f (Set.Iio (k + 4)) := by
      intro i hi j hj hij
      simp only [Set.mem_Iio] at hi hj
      exact hm (Set.mem_Iio.mpr (show i + 1 < k.succ + 4 by omega))
        (Set.mem_Iio.mpr (show j + 1 < k.succ + 4 by omega)) (Nat.succ_le_succ hij)
    have hu : m 1 ≤ ∑ i ∈ range (k + 4), f i :=
      single_le_sum (f := f) (fun i hi => hf i (mem_range.mp hi)) (mem_range.mpr (by omega : 0 < k + 4))
    have h := pairEntropy_mono (hp 0 (by omega)) (hp 1 (by omega)) le_rfl hu
    have htail := ih f hf hmono
    rw [show pairEntropy (m 0) (∑ i ∈ range (k + 4), f i) =
      negMulLog (m 0) + negMulLog (∑ i ∈ range (k + 4), f i) -
        negMulLog (m 0 + ∑ i ∈ range (k + 4), f i) by rfl, add_comm (m 0)] at h
    dsimp [f] at h htail
    rw [sum_range_succ', sum_range_succ' (fun i => negMulLog (m i)), sum_range_succ' m]
    linarith only [h, htail]

/-- For a decreasing list of length at least four, the adjacent-pair
bound leaves at least twice the final mass times `log 2`. -/
theorem adjacent_le {n : ℕ} {m : ℕ → ℝ} (hn : 4 ≤ n) (hp : ∀ i < n, 0 ≤ m i)
    (hm : AntitoneOn m (Set.Iio n)) :
    (∑ i ∈ range (n-1), pairEntropy (m i) (m (i+1))) + 2 * m (n-1) * log 2 ≤
      (∑ i ∈ range n, negMulLog (m i)) - negMulLog (∑ i ∈ range n, m i) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact chain k m hp hm

end PrimeEntropy.Tail
