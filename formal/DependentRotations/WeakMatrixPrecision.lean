import DependentRotations.WeakMatrixNet

/-!
# A uniform precision bound with the exact exponent from the tangent dimension
-/

noncomputable section
namespace DependentRotations.Mixing
open Module

variable {K E α : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [T2Space K] [DecidableEq α] {v : α → K}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (ρ : K →* (E ≃ₗᵢ[ℝ] E))

local notation "Target" => closedDerived K

def matrixNetExponent := netExponent (finrank ℝ (tangentPlane ρ Target))

theorem compact_matrix_precision (hc : ∀ y, Continuous fun g : K => ρ g y)
    (hf : Function.Injective ρ) (hv : Dense (Subgroup.closure (Set.range v) : Set K)) :
    ∃ r m : ℕ, 0 < r ∧ ∀ ε : ℝ, 0 < ε → ε ≤ Real.exp (-1) →
      ∃ M : ℕ, (M:ℝ) ≤ ((3/2:ℝ)^matrixNetExponent ρ * m) * (-Real.log ε)^matrixNetExponent ρ ∧
        ∀ b ≥ r, InitialNet Target v (rotationDist ρ) b M ε := by
  let q := finrank ℝ (tangentPlane ρ Target)
  obtain ⟨A,η,hA,hη,hloc⟩ := closedDerived_local ρ hc
  obtain ⟨L,hL,hC,hη'⟩ := netTolerance_start (A+q*(4*A+2)) hη
  have ho := open_component_of_rotation ρ hc hf
  have ht : Continuous (rotationOp ρ) :=
    continuous_rotationOp ρ (stdOrthonormalBasis ℝ E) (θ := id) hc
  obtain ⟨r,m,hr',hi⟩ := compact_initial_net (H := Target) (v := v) (d := rotationDist ρ)
    (componentDerived K).isClosed_topologicalClosure.isCompact
    (products_dense (A := Subgroup.connectedComponentOfOne K) ho
      (componentDerived K).le_topologicalClosure le_rfl hv)
    (fun _ => (ht.sub continuous_const).norm) (fun _ => (continuous_const.sub ht).norm)
    (rotation_bracket_distance ρ).diag (netTolerance_pos L 0)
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
  obtain ⟨y,hy,hp⟩ := (hi b hb).series (rotation_bracket_distance ρ) hloc hA hL hη' hC n g
  exact ⟨y,hy.trans_le herr,hp⟩

end DependentRotations.Mixing
