import DependentRotations.WeakTangentPair

/-!
# Two fixed first entries suffice for every tangent matrix
-/

noncomputable section
namespace DependentRotations.Mixing.Single

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "Op" => E →L[ℝ] E

variable {T : Submodule ℝ (E →L[ℝ] E)} {A B X Y Z : E →L[ℝ] E}

def FixedPair (T : Submodule ℝ Op) (A B : Op) : Prop :=
  A ∈ T ∧ B ∈ T ∧ ∀ X ∈ T, ∃ U ∈ T, ∃ V ∈ T, adj A U + adj B V = X

variable [FiniteDimensional ℝ E]

theorem Plane.represent (h : Plane T) : ∃ A B, FixedPair T A B := by
  obtain ⟨A,ha,B,hb,hc⟩ := h.pair
  let F := (adj A).comp (adj A) + (adj B).comp (adj B)
  let J : T →ₗ[ℝ] T := (F.domRestrict T).codRestrict T (fun x =>
    T.add_mem (h.stable ha (h.stable ha x.property)) (h.stable hb (h.stable hb x.property)))
  have hi : Function.Injective J := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have he : adj A (adj A x.val) + adj B (adj B x.val) = 0 := congrArg Subtype.val hx
    have hz := congrArg (form x.val) he
    rw [map_add,map_zero] at hz
    have heA := form_move A x.val (adj A x.val)
    have heB := form_move B x.val (adj B x.val)
    have hA := h.skew (h.stable ha x.property)
    have hB := h.skew (h.stable hb x.property)
    apply Subtype.ext
    apply hc _ x.property
    · by_contra hn
      linarith [form_positive hA hn,form_nonneg hB]
    · by_contra hn
      linarith [form_positive hB hn,form_nonneg hA]
  refine ⟨A,B,ha,hb,?_⟩
  intro X hx
  obtain ⟨U,hU⟩ := LinearMap.surjective_of_injective hi ⟨X,hx⟩
  exact ⟨_,h.stable ha U.property,_,h.stable hb U.property,congrArg Subtype.val hU⟩

end DependentRotations.Mixing.Single
