import DependentRotations.WordProjection

/-! A quantitative mean square drop for arbitrary stationary cylinder
weights satisfying the displayed quasi-Bernoulli comparison. The alphabet,
block length, Hilbert space and individual isometries are unrestricted. -/

noncomputable section
namespace DependentRotations.Mixing

open WeakFourth Mass

variable {α E : Type*} [Fintype α] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] {p : List α → ℝ} {C : ℝ}
  {T : List α → E ≃ₗᵢ[ℝ] E}

theorem angle_range (h : 1 ≤ C) : 0 ≤ 1 - C⁻¹ ∧ |1 - C⁻¹| < 1 := by
  have hc : 0 < C := zero_lt_one.trans_le h
  have hr : 0 ≤ 1 - C⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ h)
  rw [abs_of_nonneg hr]
  exact ⟨hr, sub_lt_self _ (inv_pos.mpr hc)⟩

/-- Proposition "two opposite families" with explicit exponent, valid also
at N = 1. The input contains no independence, angle or convergence estimate. -/
theorem StationaryWords.power_drop (hs : StationaryWords p) (h : WordSource p C)
    (hT : OutsideFirst T) (b N : ℕ) (hN : 0 < N) (x : E) :
    sourceCost T p b N x ≤ 49152 * (N : ℝ)^(-exponent (1-C⁻¹)) * ‖x‖^2 := by
  let P := hs.sample h (b*N)
  let L i := P.past (frame T (b*i)) (splice (b*i))
  let R i := P.future (frame T (b*i)) (splice (b*i))
  let K i := P.common (frame T (b*i))
  have ha := angle_range h.one_le
  have hp (i : ℕ) (hi : i ≤ N) :
      ‖((L i).starProjection * (R i).starProjection) ^ depth N - (K i).starProjection‖
        ≤ (1 - C⁻¹)^depth N := by
    have hd := hs.dominates h (Nat.mul_le_mul_left b hi)
    exact (hd.angle (frame T (b*i))).projection_error ha.1
      (P.common_le_past _ _) (P.common_le_future _ _) _
  have hn : ‖P.pack (fun _ => x)‖ = ‖x‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (P.const_sq x)
  unfold sourceCost
  refine cost_from_projections L R K hN ha.2 ?_ ?_ hp _ hn ?_
  · intro i j hij hj
    exact past_increases P T (Nat.mul_le_mul_left _ hij) (Nat.mul_le_mul_left _ hj)
  · intro i j hij hj
    exact future_decreases P T hT (Nat.mul_le_mul_left _ hij) (Nat.mul_le_mul_left _ hj)
  · intro i hi
    exact hs.projection_step h T hT b (Nat.mul_le_mul_left b hi) x

end DependentRotations.Mixing
