import CutOverlaps.CrossedLevels

/-! The actual supremum norm of the derivative on the invariant
compact set has bounded relative drops. There is no need to
choose a maximizing point measurably, or even to attain the
supremum. -/

noncomputable section
open Set MobiusOverlaps.Cuts
namespace CutOverlaps.Continuations
open Components TestGeometry

variable {A 𝕜 : Type*} [RCLike 𝕜] {g : A → 𝕜 → 𝕜} {Z : Set 𝕜}

def scale (g : A → 𝕜 → 𝕜) (Z : Set 𝕜) (x : Path A) (j : ℕ) :=
  sSup ((fun y => ‖deriv (composeMaps g j x) y‖) '' Z)

theorem scale_depends (g : A → 𝕜 → 𝕜) (Z : Set 𝕜) (j : ℕ) :
    Depends j (fun x => scale g Z x j) := by
  intro x y e
  change scale g Z x j = scale g Z y j
  unfold scale
  rw [maps_agree g j e]

variable (d : Distortion.Data g Z) (live : Z.Nonempty)

include d in
theorem scale_point (x : Path A) (j : ℕ) {z : 𝕜} (hz : z ∈ Z) :
    ‖deriv (composeMaps g j x) z‖ ≤ scale g Z x j := by
  refine le_csSup ?_ (mem_image_of_mem _ hz)
  refine ⟨d.ρ^j,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact d.derivative_upper j x hy

include d live in
theorem scale_bounds (x : Path A) (j : ℕ) :
    0 < scale g Z x j ∧ scale g Z x j ≤ d.ρ^j := by
  have ⟨z,hz⟩ := live
  have low := d.derivative_lower j x hz
  refine ⟨(pos_of_mul_pos_right (zero_lt_one.trans_le low)
    (pow_nonneg (zero_le_one.trans d.big) _)).trans_le (scale_point d x j hz),?_⟩
  refine csSup_le (live.image _) ?_
  rintro _ ⟨y,hy,rfl⟩
  exact d.derivative_upper j x hy

include d live in
theorem scale_upper (x : Path A) (j : ℕ) :
    scale g Z x (j+1) ≤ scale g Z x j * d.ρ := by
  refine csSup_le (live.image _) ?_
  rintro _ ⟨y,hy,rfl⟩
  change ‖deriv (composeMaps g (j+1) x) y‖ ≤ _
  have high := (d.step (x j) _ hy _ hy).high
  rw [dslope_same] at high
  rw [composeMaps,deriv_comp _ (d.derivative j x (d.forward _ hy)) (d.diff _ _ hy),norm_mul]
  exact mul_le_mul (scale_point d x j (d.forward _ hy)) high (norm_nonneg _)
    (scale_bounds d live x j).1.le

include d live in
theorem scale_lower (x : Path A) (j : ℕ) :
    scale g Z x j ≤ d.maximum*d.C * scale g Z x (j+1) := by
  refine csSup_le (live.image _) ?_
  rintro _ ⟨y,hy,rfl⟩
  have lower := (d.step (x j) _ hy _ hy).minimum
  have pos := zero_le_one.trans d.large
  have growth := (d.derivatives j x (d.forward (x j) hy) hy).upper
  refine growth.trans ?_
  calc
    _ ≤ d.maximum * (‖deriv (composeMaps g j x) (g (x j) y)‖ *
          (d.C * ‖deriv (g (x j)) y‖)) := by
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (norm_nonneg _) lower) pos
    _ = d.maximum*d.C * ‖deriv (composeMaps g (j+1) x) y‖ := by
      rw [composeMaps,deriv_comp _ (d.derivative j x (d.forward _ hy)) (d.diff _ _ hy),norm_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (scale_point d x _ hy)
      (mul_nonneg pos (zero_le_one.trans d.big))

include d live in
theorem derivative_drop :
    ∃ D : ℕ, ∀ x : Path A, Drop (scale g Z x) D := by
  obtain ⟨D,large⟩ := pow_unbounded_of_one_lt (d.maximum*d.C) (by norm_num : (1:ℝ)<2)
  exact ⟨D,fun x j => (scale_lower d live x j).trans
    (mul_le_mul_of_nonneg_right large.le (scale_bounds d live x _).1.le)⟩

end CutOverlaps.Continuations
