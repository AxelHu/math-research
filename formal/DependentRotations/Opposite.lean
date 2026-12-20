import DependentRotations.VariationEstimate

/-! A lower bound for the angle away from the common subspace
gives a uniform error bound for alternating orthogonal projections. -/

noncomputable section
namespace DependentRotations

open scoped InnerProductSpace
open Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {L R K : Submodule ℝ E} [L.HasOrthogonalProjection]
  [R.HasOrthogonalProjection] [K.HasOrthogonalProjection] {ρ : ℝ}

/-- A one-sided form suffices, since the projection identity
already gives a nonnegative inner product. -/
def AngleBound (L R K : Submodule ℝ E) (ρ : ℝ) : Prop :=
  ∀ x ∈ L, x ∈ Kᗮ → ∀ y ∈ R, y ∈ Kᗮ →
    inner ℝ x y ≤ ρ * ‖x‖ * ‖y‖

omit [K.HasOrthogonalProjection] in
theorem preserves_orthogonal (h : K ≤ L) {v : E} (hv : v ∈ Kᗮ) :
    L.starProjection v ∈ Kᗮ := by
  refine (K.mem_orthogonal _).mpr ?_
  intro u hu
  have h₀ := (K.mem_orthogonal _).mp hv u hu
  have h₁ := (L.mem_orthogonal _).mp (sub_starProjection_mem_orthogonal v) u (h hu)
  rw [inner_sub_right, h₀, zero_sub, neg_eq_zero] at h₁
  exact h₁

omit [R.HasOrthogonalProjection] [K.HasOrthogonalProjection] in
theorem AngleBound.single (h : AngleBound L R K ρ) (hρ : 0 ≤ ρ)
    (hl : K ≤ L) {v : E} (hv : v ∈ R) (hk : v ∈ Kᗮ) :
    ‖L.starProjection v‖ ≤ ρ * ‖v‖ := by
  have hp := L.starProjection_apply_mem v
  have h₁ := h _ hp (preserves_orthogonal hl hk) v hv hk
  have h₂ := (L.mem_orthogonal _).mp (sub_starProjection_mem_orthogonal v) _ hp
  rw [inner_sub_right, real_inner_self_eq_norm_sq, sub_eq_zero] at h₂
  rw [h₂, sq] at h₁
  rcases (norm_nonneg (L.starProjection v)).eq_or_lt with hz | hz
  · rw [← hz]
    exact mul_nonneg hρ (norm_nonneg _)
  exact le_of_mul_le_mul_left (by linarith only [h₁]) hz

omit [K.HasOrthogonalProjection] in
theorem AngleBound.power (h : AngleBound L R K ρ) (hρ : 0 ≤ ρ)
    (hl : K ≤ L) (hr : K ≤ R) (n : ℕ) {v : E} (hv : v ∈ Kᗮ) :
    ((L.starProjection * R.starProjection)^n) v ∈ Kᗮ ∧
      ‖((L.starProjection * R.starProjection)^n) v‖ ≤ ρ^n * ‖v‖ := by
  induction n with
  | zero => simpa using hv
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply]
    have hy := preserves_orthogonal hr ih.1
    refine ⟨preserves_orthogonal hl hy, ?_⟩
    refine (h.single hρ hl (R.starProjection_apply_mem _) hy).trans ?_
    rw [pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left ((R.norm_starProjection_apply_le _).trans ih.2) hρ

theorem AngleBound.projection_error (h : AngleBound L R K ρ) (hρ : 0 ≤ ρ)
    (hl : K ≤ L) (hr : K ≤ R) (n : ℕ) :
    ‖(L.starProjection * R.starProjection)^n - K.starProjection‖ ≤ ρ^n := by
  refine ContinuousLinearMap.opNorm_le_bound _ (pow_nonneg hρ _) ?_
  intro v
  have hfix (j : ℕ) :
      ((L.starProjection * R.starProjection)^j) (K.starProjection v) = K.starProjection v := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hk := K.starProjection_apply_mem v
      rw [pow_succ', ContinuousLinearMap.mul_apply, ih, ContinuousLinearMap.mul_apply,
        starProjection_eq_self_iff.mpr (hr hk), starProjection_eq_self_iff.mpr (hl hk)]
  have ha := (h.power hρ hl hr n (sub_starProjection_mem_orthogonal (K := K) v)).2
  rw [map_sub, hfix] at ha
  rw [ContinuousLinearMap.sub_apply]
  refine ha.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hρ n))
  rw [← starProjection_orthogonal_val]
  exact Kᗮ.norm_starProjection_apply_le v

end DependentRotations
