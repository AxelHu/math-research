import DependentRotations.WeakMomentMaximum

/-!
# A nonzero shortest projection has a positive second variation
-/

noncomputable section
namespace DependentRotations.Mixing.Single

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "Op" => E →L[ℝ] E

variable {T : Submodule ℝ (E →L[ℝ] E)} {A B X Y Z : E →L[ℝ] E}

theorem slope_zero {a d : ℝ} (h : ∀ t : ℝ, t * a ≤ t^2 * d) : a = 0 := by
  by_contra ha
  by_cases hd : 0 < d
  · let t := a / (2*d)
    have ht : t ≠ 0 := div_ne_zero ha (by positivity)
    have he : a = t * (2*d) := (div_mul_cancel₀ a (by positivity : 2*d ≠ 0)).symm
    have hh := h t
    rw [he] at hh
    nlinarith [mul_pos (sq_pos_of_ne_zero ht) hd]
  · have hn : a^2 * d ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) (not_lt.mp hd)
    nlinarith [h a, sq_pos_of_ne_zero ha]

variable [FiniteDimensional ℝ E]

theorem Plane.positive_moment (h : Plane T) (ha : A ∈ T) (hb : B ∈ T)
    (hab : adj A B = 0) (hn : B ≠ 0) (U : Op) :
    ∃ Y ∈ image T B, 0 < moment B Y (B + adj A U) := by
  obtain ⟨Y,hy,hny,c,hc,hm⟩ := h.max_moment hb hn U
  have ht := h.stable_image ha (show adj B A = 0 by rw [adj_swap,hab,neg_zero]) hy
  have hz : -moment B Y (adj A U) = 0 := by
    apply slope_zero (d := c * form (adj A Y) (adj A Y) - moment B (adj A Y) U)
    intro t
    have hw := hm _ ((image T B).add_mem hy ((image T B).smul_mem t ht))
    rw [moment_variation hab,form_variation,hc] at hw
    linarith
  have hn' : adj Y B ≠ 0 := by
    intro he
    exact hny (h.image_zero hb hy (by rw [adj_swap,he,neg_zero]))
  refine ⟨Y,hy,?_⟩
  rw [moment_add,neg_eq_zero.mp hz,add_zero]
  exact form_positive (h.skew (h.stable (h.image_le hb hy) hb)) hn'

end DependentRotations.Mixing.Single
