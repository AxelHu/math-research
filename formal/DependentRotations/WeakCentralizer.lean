import DependentRotations.WeakNearCentral

/-!
# From nearby commutation to the whole identity component
-/

noncomputable section
namespace DependentRotations.Mixing

variable {K E : Type*} [Group K] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (ρ : K →* (E ≃ₗᵢ[ℝ] E))

def operatorCentralizer (X : E →L[ℝ] E) : Subgroup K where
  carrier := {a | rotationOp ρ a * X = X * rotationOp ρ a}
  one_mem' := by simp [rotationOp_one]
  mul_mem' := by
    intro a b ha hb
    change rotationOp ρ a * X = X * rotationOp ρ a at ha
    change rotationOp ρ b * X = X * rotationOp ρ b at hb
    change rotationOp ρ (a*b) * X = X * rotationOp ρ (a*b)
    rw [rotationOp_mul,mul_assoc,hb,← mul_assoc,ha,mul_assoc]
  inv_mem' := by
    intro a ha
    change rotationOp ρ a * X = X * rotationOp ρ a at ha
    have he := congrArg (fun y => rotationOp ρ a⁻¹ * y * rotationOp ρ a⁻¹) ha
    dsimp only at he
    rw [← mul_assoc (rotationOp ρ a⁻¹) (rotationOp ρ a),← rotationOp_mul,
      inv_mul_cancel,rotationOp_one,one_mul,mul_assoc (rotationOp ρ a⁻¹) (X*rotationOp ρ a),
      mul_assoc X,← rotationOp_mul,mul_inv_cancel,rotationOp_one,mul_one] at he
    exact he.symm

variable [TopologicalSpace K] [IsTopologicalGroup K] [FiniteDimensional ℝ E]
  {H : Subgroup K} [H.Normal] {X : E →L[ℝ] E}

theorem centralizes_component (hc : ∀ y, Continuous fun g : K => ρ g y)
    (hx : X ∈ tangentPlane ρ H) (htr : ∀ Z ∈ bracketPlane ρ H, opTrace (X*Z) = 0) :
    Subgroup.connectedComponentOfOne K ≤ operatorCentralizer ρ X := by
  have ht : Continuous (rotationOp ρ) :=
    continuous_rotationOp ρ (stdOrthonormalBasis ℝ E) (θ := id) hc
  have ho : IsOpen {g | ‖rotationOp ρ g - 1‖ < 1} :=
    isOpen_lt (ht.sub continuous_const).norm continuous_const
  have hu : (1:K) ∈ {g | ‖rotationOp ρ g - 1‖ < 1} := by simp [rotationOp_one]
  have h := (operatorCentralizer ρ X).isOpen_of_mem_nhds
    (Filter.mem_of_superset (ho.mem_nhds hu) (fun g hg => commutes_nearby hx htr g hg))
  have hcl : IsClopen (operatorCentralizer ρ X : Set K) :=
    ⟨(operatorCentralizer ρ X).isClosed_of_isOpen h,h⟩
  exact hcl.connectedComponent_subset (operatorCentralizer ρ X).one_mem

end DependentRotations.Mixing
