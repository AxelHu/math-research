import DependentRotations.WeakShort

/-!
# A uniform precision bound for every sufficiently large block length
-/

noncomputable section
namespace DependentRotations.Mixing

variable {K E α : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [DecidableEq α] {v : α → K} {q : ℕ} {A η : ℝ}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (ρ : K →* (E ≃ₗᵢ[ℝ] E))

theorem rotation_precision [LocallyConnectedSpace K]
    (hv : Dense (Subgroup.closure (Set.range v) : Set K))
    (hr : ∀ y, Continuous fun g : K => ρ g y)
    (hc : LocalBrackets (closedDerived K) (rotationDist ρ) q A η)
    (hA : 0 ≤ A) (hη : 0 < η) :
    ∃ r m : ℕ, 0 < r ∧ ∀ ε : ℝ, 0 < ε → ε ≤ Real.exp (-1) →
      ∃ M : ℕ, (M:ℝ) ≤ ((3/2:ℝ)^netExponent q * m) * (-Real.log ε)^netExponent q ∧
        ∀ b ≥ r, InitialNet (closedDerived K) v (rotationDist ρ) b M ε := by
  obtain ⟨L,hL,hC,hη'⟩ := netTolerance_start (A+q*(4*A+2)) hη
  obtain ⟨r,m,hr',hi⟩ := rotation_initial_net ρ hv hr (netTolerance_pos L 0)
  refine ⟨r,m,hr',fun ε he hu => ?_⟩
  have hl : 1/(1:ℝ) ≤ Real.log ε⁻¹ := by
    rw [Real.log_inv,div_one]
    have := Real.log_le_log he hu
    rw [Real.log_exp] at this
    linarith
  obtain ⟨n,herr,hlen⟩ := netCost q m hL zero_lt_one (inv_pos.mpr he) hl
  rw [Real.log_inv, mul_one] at hlen
  rw [Real.rpow_neg_one,inv_inv] at herr
  refine ⟨_,hlen,fun b hb g => ?_⟩
  obtain ⟨y,hy,hp⟩ := (hi b hb).series (rotation_bracket_distance ρ) hc hA hL hη' hC n g
  exact ⟨y,hy.trans_le herr,hp⟩

end DependentRotations.Mixing
