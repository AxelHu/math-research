import DependentRotations.WeakOrbitGradient

/-!
# Minimizing the projected norm on the compact orbit
-/

noncomputable section
namespace DependentRotations.Mixing.Single

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "Op" => E →L[ℝ] E

variable {K : Type*} [Group K] {ρ : K →* (E ≃ₗᵢ[ℝ] E)} {H : Subgroup K}
  {X Y Z : E →L[ℝ] E}
variable {B : E →L[ℝ] E} {P : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E)}

variable [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace H]
  [FiniteDimensional ℝ E] [H.Normal]

theorem orbit_minimum (hc : ∀ y, Continuous fun g : K => ρ g y)
    {A : Op} (s : Splitting (tangentPlane ρ H) A P) (hx : X ∈ tangentPlane ρ H) :
    ∃ g : H, ∀ k : H, Rise P (P (conjOp ρ g.val X)) (shift ρ k.val (conjOp ρ g.val X)) := by
  have ht : Continuous (rotationOp ρ) :=
    continuous_rotationOp ρ (stdOrthonormalBasis ℝ E) (θ := id) hc
  let f (g : H) := P (conjOp ρ g.val X)
  have h₁ : Continuous (fun g : H => rotationOp ρ g.val) := ht.comp continuous_subtype_val
  have h₂ : Continuous (fun g : H => rotationOp ρ g.val⁻¹) := ht.comp continuous_subtype_val.inv
  have hf : Continuous f := P.continuous.comp ((h₁.mul continuous_const).mul h₂)
  have hq : Continuous fun g => form (f g) (f g) :=
    form_continuous.comp (hf.prodMk hf)
  obtain ⟨g,_,hg⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hq.continuousOn
  refine ⟨g,fun k => ?_⟩
  have h : form (P (conjOp ρ g.val X)) (P (conjOp ρ g.val X)) ≤
      form (P (conjOp ρ (k*g).val X)) (P (conjOp ρ (k*g).val X)) :=
    hg (Set.mem_univ (k*g))
  rw [Subgroup.coe_mul,conjOp_mul] at h
  exact s.increment (tangentPlane_conj hx _) (tangentPlane_conj (tangentPlane_conj hx _) _) h

end DependentRotations.Mixing.Single
