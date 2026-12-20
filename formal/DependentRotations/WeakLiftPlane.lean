import DependentRotations.WeakLiftSum

/-!
# Projecting to the span of brackets and lifting that projection

The number of pairs is the dimension of the span. No basis has to be
specified as input.
-/

noncomputable section
namespace DependentRotations.Mixing
open Module

variable {K E : Type*} [Group K] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (ρ : K →* (E ≃ₗᵢ[ℝ] E)) (H : Subgroup K)

def bracketPlane := Submodule.span ℝ (tangentBrackets ρ H)

theorem projection_lift :
    ∃ P : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E),
      (∀ U, P (P U) = P U) ∧ (∀ U ∈ bracketPlane ρ H, P U = U) ∧
      BracketLift ρ H (finrank ℝ (bracketPlane ρ H)) P := by
  classical
  obtain ⟨s,hs,hspan,hi⟩ := exists_linearIndependent ℝ (tangentBrackets ρ H)
  letI : Finite s := hi.finite
  letI : Fintype s := Fintype.ofFinite s
  let W := Submodule.span ℝ (Set.range (fun z : s => z.val))
  have hw : W = bracketPlane ρ H := by
    have hr : Set.range (fun z : s => z.val) = s := by
      ext z
      constructor
      · rintro ⟨i,rfl⟩
        exact i.property
      · exact fun hz => ⟨⟨z,hz⟩,rfl⟩
    exact (congrArg (Submodule.span ℝ) hr).trans hspan
  let b : Basis s ℝ W := Basis.span hi
  obtain ⟨W',hc⟩ := W.exists_isCompl
  let p := W.linearProjOfIsCompl W' hc
  let P := LinearMap.toContinuousLinearMap (Submodule.IsCompl.projection hc)
  let φ (i : s) := LinearMap.toContinuousLinearMap ((b.coord i).comp p)
  have he : (⇑P) = fun U => ∑ i : s, φ i U • i.val := by
    funext U
    change (p U : E →L[ℝ] E) = ∑ i : s, (b.repr (p U)) i • i.val
    have hh := congrArg W.subtype (b.sum_repr (p U))
    rw [map_sum] at hh
    have bi (i : s) : W.subtype (b i) = i.val := by
      change ((Basis.span hi i).val) = i.val
      rw [Basis.span_apply]
    simpa only [map_smul,bi] using hh.symm
  rw [← hw]
  refine ⟨P,?_,?_,?_⟩
  · intro U
    exact (Submodule.IsCompl.projection_eq_self_iff hc _).mpr
      (Submodule.IsCompl.projection_apply_mem hc U)
  · intro U hU
    exact (Submodule.IsCompl.projection_eq_self_iff hc U).mpr hU
  · rw [he,finrank_eq_card_basis b]
    simpa only [Finset.card_univ] using coordinate_sum_lift (fun i : s => i.val)
      (fun i => hs i.property) φ Finset.univ

end DependentRotations.Mixing
