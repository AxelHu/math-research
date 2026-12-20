import RotatingProducts.Alternating

/-! Uniform norms after bounded basis changes on exterior powers. -/

noncomputable section

namespace RotatingProducts

open Finset

variable {n : ℕ} {𝕜 : Type*} [NormedField 𝕜] {C : ℝ}

def BoundedEntries (B : Square 𝕜 n) (C : ℝ) : Prop := ∀ i j, ‖B i j‖ ≤ C

theorem BoundedEntries.mul {B T : Square 𝕜 n} {D : ℝ}
    (h : BoundedEntries B C) (g : BoundedEntries T D) (hc : 0 ≤ C) :
    BoundedEntries (B * T) ((n : ℝ) * (C * D)) := by
  intro i j
  rw [Matrix.mul_apply]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _a : Fin n, C * D := by
      refine sum_le_sum ?_
      intro a _
      rw [norm_mul]
      exact mul_le_mul (h _ _) (g _ _) (norm_nonneg _) hc
    _ = _ := by simp

/-- Bound for a fixed exterior degree. -/
def changeCost (n k : ℕ) (C : ℝ) : ℝ :=
  (n : ℝ) * (C * ((n : ℝ) ^ k * C ^ k))

/-- Uniform over all degrees from one to n. -/
def scaleCost (n : ℕ) (C : ℝ) : ℝ := 1 + ∑ k : Fin n, changeCost n k.val C

theorem scaleCost_one (hc : 0 ≤ C) : 1 ≤ scaleCost n C := by
  apply le_add_of_nonneg_right
  exact sum_nonneg fun _ _ => by unfold changeCost; positivity

theorem changeCost_le (hc : 0 ≤ C) (k : Fin n) :
    changeCost n k.val C ≤ scaleCost n C := by
  apply le_add_of_nonneg_of_le zero_le_one
  exact single_le_sum (f := fun i : Fin n => changeCost n i.val C)
    (fun _ _ => by unfold changeCost; positivity) (mem_univ k)

theorem transform_bound {k : Fin n} {B : Square 𝕜 n}
    (hc : 0 ≤ C) (hB : BoundedEntries B C) (w : ArrayOf 𝕜 n k.val)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : ∀ i I, ‖w i I‖ * a ≤ b)
    (j : Fin n) (J : Row n k.val) :
    ‖transform B w j J‖ * a ≤ scaleCost n C * b := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (changeCost_le hc k) hb)
  have aux (i : Fin n) :
      ‖∑ I, powerEntry B J I * w i I‖ * a ≤ (n : ℝ) ^ k.val * (C ^ k.val * b) := by
    apply (mul_le_mul_of_nonneg_right (norm_sum_le _ _) ha).trans
    rw [sum_mul]
    calc
      _ ≤ ∑ _I : Row n k.val, C ^ k.val * b := by
        refine sum_le_sum ?_
        intro I _
        rw [norm_mul, mul_assoc]
        exact mul_le_mul (power_entry_norm hB J I) (hw i I)
          (mul_nonneg (norm_nonneg _) ha) (pow_nonneg hc _)
      _ = _ := by simp [Row]
  unfold transform
  apply (mul_le_mul_of_nonneg_right (norm_sum_le _ _) ha).trans
  rw [sum_mul]
  calc
    _ ≤ ∑ _i : Fin n, C * ((n : ℝ) ^ k.val * (C ^ k.val * b)) := by
      refine sum_le_sum ?_
      intro i _
      rw [norm_mul, mul_assoc]
      exact mul_le_mul (hB _ _) (aux i) (mul_nonneg (norm_nonneg _) ha) hc
    _ = _ := by simp [changeCost, mul_assoc]

/-- A nonzero pivot in another basis, with explicitly bounded inverse.
There is no assumption that the norm has a continuous value group. -/
theorem exterior_pivot {k : Fin n} {B T : Square 𝕜 n}
    (hc : 0 ≤ C) (hB : BoundedEntries B C) (hBT : B * T = 1)
    (v : Exterior 𝕜 n k.val) (hv : ∃ i I, 1 ≤ ‖exteriorEntry v 1 i I‖) :
    ∃ c : 𝕜, ‖c‖ ≤ scaleCost n C ∧ ∃ i I, 1 ≤ ‖exteriorEntry (c • v) T i I‖ := by
  obtain ⟨j, J, hj⟩ := hv
  let w := exteriorEntry v T
  let l (u : Fin n × Row n k.val) := ‖w u.1 u.2‖
  obtain ⟨⟨i, I⟩, _, hm⟩ := exists_max_image (univ : Finset (Fin n × Row n k.val)) l
    ⟨(j, J), mem_univ _⟩
  have hmax (a L) : ‖w a L‖ * 1 ≤ ‖w i I‖ := by
    rw [mul_one]
    exact hm (a, L) (mem_univ _)
  have h : 1 ≤ scaleCost n C * ‖w i I‖ := by
    apply hj.trans
    have hz := transform_bound hc hB w zero_le_one (norm_nonneg _) hmax j J
    unfold w at hz
    rw [← exterior_product, hBT, mul_one] at hz
    exact hz
  have hn : w i I ≠ 0 := by
    intro hz
    rw [hz, norm_zero, mul_zero] at h
    exact zero_lt_one.not_ge h
  refine ⟨(w i I)⁻¹, ?_, i, I, ?_⟩
  · rw [norm_inv]
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hn)
    rwa [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
  · change 1 ≤ ‖(w i I)⁻¹ * w i I‖
    rw [inv_mul_cancel₀ hn, norm_one]

end RotatingProducts
