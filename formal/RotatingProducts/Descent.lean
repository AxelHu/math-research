import RotatingProducts.Eliminate

/-! A uniform entry bound obtained by descending through the columns.
The cut may depend on the column. Neither the number nor the sizes of
the gaps enter the constant. -/

noncomputable section

namespace RotatingProducts

open Finset

variable {n : ℕ} {C : ℝ} {s : Fin n → ℝ}

/-- There is a later large gap, or the end, on a comparable scale. -/
theorem find_gap (hc : 1 ≤ C) (pos : ∀ i, 0 < s i) (i : Fin n) :
    ∃ k, i ≤ k ∧ s i ≤ C ^ n * s k ∧ Gap s C k := by
  let T := univ.filter fun k : Fin n => i ≤ k ∧ s i ≤ C ^ (k.val - i.val) * s k
  have hi : i ∈ T := by simp [T]
  let k := T.max' ⟨i, hi⟩
  have hk : k ∈ T := T.max'_mem _
  obtain ⟨hik, hscale⟩ := (mem_filter.mp hk).2
  refine ⟨k, hik, hscale.trans ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc (by omega)) (pos k).le
  intro j hj
  by_contra! h
  have hjT : j ∈ T := by
    refine mem_filter.mpr ⟨mem_univ j, hik.trans hj.le, ?_⟩
    calc
      _ ≤ C ^ (k.val - i.val) * s k := hscale
      _ ≤ C ^ (k.val - i.val) * (C * s j) :=
        mul_le_mul_of_nonneg_left h (pow_nonneg (zero_le_one.trans hc) _)
      _ = C ^ (k.val - i.val + 1) * s j := by rw [pow_succ, mul_assoc]
      _ ≤ C ^ (j.val - i.val) * s j :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc (by omega)) (pos j).le
  exact hj.not_ge (T.le_max' j hjT)

/-- Total bound for the first term of the elimination at any cut. -/
def headCost (n : ℕ) (C : ℝ) : ℝ :=
  ∑ k : Fin n, (n : ℝ) ^ k.val * (C ^ k.val * C)

/-- Explicit, intentionally coarse bound after h steps of descent. -/
def budget (n : ℕ) (C : ℝ) : ℕ → ℝ
  | 0 => 0
  | h + 1 => C ^ n * (C + (headCost n C + (n : ℝ) * (C * budget n C h)))

theorem headCost_nonneg (hc : 0 ≤ C) : 0 ≤ headCost n C :=
  sum_nonneg fun _ _ => by positivity

theorem budget_nonneg (hc : 0 ≤ C) (h : ℕ) : 0 ≤ budget n C h := by
  have hcost : 0 ≤ headCost n C := headCost_nonneg hc
  induction h with
  | zero => exact le_refl _
  | succ h ih =>
    rw [budget]
    positivity

variable {𝕜 : Type*} [NormedField 𝕜] {S R : Fin n → Fin n → 𝕜}

/-- Algebraic input after choosing comparable diagonal scales. The
arrays at different gaps can be chosen independently. -/
structure Comparison (s : Fin n → ℝ) (C : ℝ) (S R : Fin n → Fin n → 𝕜) : Prop where
  one : 1 ≤ C
  pos : ∀ i, 0 < s i
  anti : Antitone s
  inv : LeftInverse S R
  forward : ∀ i j, ‖R i j‖ ≤ C
  backward : ∀ i j, ‖S i j‖ ≤ C
  output : ∀ k, (∃ j, k < j) → Gap s C k → ∃ w, Witness s C R k w

theorem Comparison.descent (cmp : Comparison s C S R) (h : ℕ)
    (i j : Fin n) (hi : n ≤ i.val + h) :
    ‖R j i‖ * s i ≤ budget n C h * s j := by
  have hc : 0 ≤ C := zero_le_one.trans cmp.one
  induction h generalizing i with
  | zero => omega
  | succ h ih =>
    obtain ⟨k, hik, hscale, hgap⟩ := find_gap cmp.one cmp.pos i
    let D := budget n C h
    have hd : 0 ≤ D := budget_nonneg hc h
    have hhead : 0 ≤ headCost n C := headCost_nonneg hc
    let E := C + (headCost n C + (n : ℝ) * (C * D))
    have hstep : ‖R j i‖ * s k ≤ E * s j := by
      by_cases hj : j ≤ k
      · have hCE : C ≤ E := le_add_of_nonneg_right (by positivity)
        exact mul_le_mul ((cmp.forward j i).trans hCE) (cmp.anti hj)
          (cmp.pos k).le (hc.trans hCE)
      obtain ⟨w, hw⟩ := cmp.output k ⟨j, lt_of_not_ge hj⟩ hgap
      have htail (a) (ha : k < a) : ‖R j a‖ * s a ≤ D * s j := ih a (by omega)
      have hcost : (n : ℝ) ^ k.val * (C ^ k.val * C) ≤ headCost n C :=
        single_le_sum (f := fun t : Fin n => (n : ℝ) ^ t.val * (C ^ t.val * C))
          (fun _ _ => by positivity) (mem_univ k)
      apply (hw.step cmp.inv cmp.pos cmp.anti hc hd cmp.backward hgap i j hik htail).trans
      apply mul_le_mul_of_nonneg_right _ (cmp.pos j).le
      exact (add_le_add_left hcost _).trans (le_add_of_nonneg_left hc)
    calc
      _ ≤ ‖R j i‖ * (C ^ n * s k) := mul_le_mul_of_nonneg_left hscale (norm_nonneg _)
      _ = C ^ n * (‖R j i‖ * s k) := mul_left_comm _ _ _
      _ ≤ C ^ n * (E * s j) := mul_le_mul_of_nonneg_left hstep (pow_nonneg hc _)
      _ = budget n C (h + 1) * s j := by rw [budget, mul_assoc]

/-- Arbitrary-degree exterior quotient estimate in diagonal coordinates.
This is uniform over fields and over all choices of compatible witnesses. -/
theorem Comparison.entries (cmp : Comparison s C S R) (i j : Fin n) :
    ‖R j i‖ * s i ≤ budget n C n * s j :=
  cmp.descent n i j (by omega)

end RotatingProducts
