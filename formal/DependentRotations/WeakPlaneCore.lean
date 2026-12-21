import DependentRotations.WeakSkewForm

/-!
# The centerless skew space on the closed derived subgroup
-/

noncomputable section
namespace DependentRotations.Mixing.Single

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "Op" => E →L[ℝ] E

variable [FiniteDimensional ℝ E] {X : E →L[ℝ] E}

theorem form_nonneg (h : SkewReal X) : 0 ≤ form X X := by
  let b := stdOrthonormalBasis ℝ E
  change 0 ≤ -LinearMap.trace ℝ E (X*X).toLinearMap
  rw [LinearMap.trace_eq_sum_inner _ b,neg_nonneg]
  apply Finset.sum_nonpos
  intro i _
  change inner ℝ (b i) (X (X (b i))) ≤ 0
  linarith [h (b i) (X (b i)),real_inner_self_nonneg (x := X (b i))]

theorem form_positive (h : SkewReal X) (hn : X ≠ 0) : 0 < form X X := by
  apply lt_of_le_of_ne (form_nonneg h)
  intro he
  apply hn
  apply h.eq_zero_of_trace (a := 1) (by simp)
  rw [mul_one]
  exact neg_eq_zero.mp he.symm

structure Plane (T : Submodule ℝ Op) : Prop where
  skew : ∀ {X}, X ∈ T → SkewReal X
  stable : ∀ {X Y}, X ∈ T → Y ∈ T → adj X Y ∈ T
  center : ∀ {X}, X ∈ T → (∀ Y ∈ T, adj X Y = 0) → X = 0

theorem derived_plane {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    (ρ : K →* (E ≃ₗᵢ[ℝ] E)) (hc : ∀ y, Continuous fun g : K => ρ g y) :
    Plane (tangentPlane ρ (closedDerived K)) := by
  haveI : (closedDerived K).Normal := closedDerived_normal
  refine ⟨fun h => tangentPlane_skew h, fun h k => bracketPlane_le_tangent
    (bracket_mem_of_planes h k), ?_⟩
  intro X hx hz
  apply no_central_tangent ρ hc X hx
  apply centralizes_component ρ hc hx
  intro Z hZ
  unfold bracketPlane at hZ
  induction hZ using Submodule.span_induction with
  | mem Z hZ =>
    obtain ⟨U,hU,V,_,rfl⟩ := hZ
    rw [← opTrace_bracket,← adj_apply,hz U (Submodule.subset_span hU),zero_mul,map_zero]
  | zero => simp
  | add U V _ _ hU hV => rw [mul_add,map_add,hU,hV,zero_add]
  | smul c U _ hu => rw [mul_smul_comm,map_smul,hu,smul_zero]

end DependentRotations.Mixing.Single
