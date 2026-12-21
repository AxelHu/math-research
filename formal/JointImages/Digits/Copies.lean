import JointImages.Digits.Samples

/-!
# Preserving exact sumsets under replication

Use a common affine recentering after taking the weighted sum of copies.
Each form of the full word table factors through one exact output of the seed
per coordinate, even after restricting to an arbitrary subtable.
-/

open Finset
noncomputable section
namespace JointImages.Digits

variable {P : Finset ℝ} {l R : ℕ}

/-- A common rescaling and translation into the unit interval. -/
def point (s : ℝ) (u : Sample l R) (x : Word P l) : ℝ :=
  1 / 2 + score u x / s

theorem point_mem {s M : ℝ} (hs : 0 < s) (hP : ∀ x ∈ P, |x| ≤ M)
    (hscale : 2 * ((l : ℝ) * (R * M)) ≤ s) (u : Sample l R) (x : Word P l) :
    point s u x ∈ Set.Icc (0 : ℝ) 1 := by
  have h := abs_le.mp (score_bound hP u x)
  have hl : -(1 / 2) ≤ score u x / s := (le_div_iff₀ hs).mpr (by linarith [h.1])
  have hr : score u x / s ≤ 1 / 2 := (div_le_iff₀ hs).mpr (by linarith [h.2])
  unfold point
  exact ⟨by linarith, by linarith⟩

theorem point_gap {s δ : ℝ} (hs : 0 < s) {u : Sample l R} {x y : Word P l}
    (h : δ * s ≤ |score u x - score u y|) :
    δ ≤ |point s u x - point s u y| := by
  rwa [point, point, add_sub_add_left_eq_sub, ← sub_div, abs_div, abs_of_pos hs,
    le_div_iff₀ hs]

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem copy_identity (c : I → ℝ) (u : Sample l R) (s : ℝ)
    (x : I → Word P l) :
    ∑ i, c i * point s u (x i) =
      (∑ i, c i * (1 / 2)) + (∑ j, ((u j).val : ℝ) * ∑ i, c i * (x i j : ℝ)) / s := by
  simp only [point, score, mul_add, div_eq_mul_inv, ← mul_assoc _ _ s⁻¹, sum_add_distrib,
    ← sum_mul _ _ s⁻¹, mul_sum]
  congr 2
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => mul_left_comm _ _ _

/-- No separation of the output values, and no independence of the retained
words, is required for this exact count. -/
theorem outputs_copies (c : I → ℝ) (u : Sample l R) (s : ℝ) (T : Finset (Word P l)) :
    (outputs c (T.image (point s u))).card ≤ (outputs c P).card ^ l := by
  let val := fun y : Word (outputs c P) l =>
    (∑ i, c i * (1 / 2)) + score u y / s
  have sub : outputs c (T.image (point s u)) ⊆ univ.image val := by
    intro z hz
    obtain ⟨w, _, rfl⟩ := mem_image.mp hz
    have hx (i : I) : ∃ x : Word P l, point s u x = (w i : ℝ) := by
      obtain ⟨x, _, hx⟩ := mem_image.mp (w i).property
      exact ⟨x, hx⟩
    choose x hx using hx
    let y : Word (outputs c P) l := fun j =>
      ⟨∑ i, c i * (x i j : ℝ), mem_image.mpr ⟨fun i => x i j, mem_univ _, rfl⟩⟩
    refine mem_image.mpr ⟨y, mem_univ _, ?_⟩
    exact (copy_identity c u s x).symm.trans
      (sum_congr rfl fun i _ => congrArg (c i * ·) (hx i))
  exact (card_le_card sub).trans (card_image_le.trans (by simp [Word]))

end JointImages.Digits
