import DependentRotations.WeakPlaneCore

/-!
# The image of the bracket map and its kernel
-/

noncomputable section
namespace DependentRotations.Mixing.Single

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "Op" => E →L[ℝ] E

variable {T : Submodule ℝ (E →L[ℝ] E)} {A B X Y Z : E →L[ℝ] E}

def image (T : Submodule ℝ Op) (A : Op) : Submodule ℝ Op := ((adj A).domRestrict T).range

theorem image_iff : X ∈ image T A ↔ ∃ U ∈ T, adj A U = X := by
  constructor
  · rintro ⟨U,rfl⟩
    exact ⟨U,U.property,rfl⟩
  · rintro ⟨U,hU,rfl⟩
    exact ⟨⟨U,hU⟩,rfl⟩

theorem in_image (A : Op) (hx : X ∈ T) : adj A X ∈ image T A :=
  image_iff.mpr ⟨_,hx,rfl⟩

theorem Plane.image_le (h : Plane T) (ha : A ∈ T) : image T A ≤ T := by
  intro U hu
  obtain ⟨Y,hY,rfl⟩ := image_iff.mp hu
  exact h.stable ha hY

theorem orthogonal (hx : X ∈ image T A) (hy : adj A Y = 0) : form X Y = 0 := by
  obtain ⟨U,_,rfl⟩ := image_iff.mp hx
  rw [form_move,hy,map_zero,neg_zero]

theorem Plane.stable_image (h : Plane T) (hb : B ∈ T) (hab : adj A B = 0)
    (hx : X ∈ image T A) : adj B X ∈ image T A := by
  obtain ⟨U,hU,rfl⟩ := image_iff.mp hx
  rw [jacobi,adj_swap B A,hab,neg_zero,map_zero,LinearMap.zero_apply,zero_add]
  exact in_image _ (h.stable hb hU)

variable [FiniteDimensional ℝ E]

theorem Plane.image_zero (h : Plane T) (ha : A ∈ T)
    (hx : X ∈ image T A) (hz : adj A X = 0) : X = 0 := by
  by_contra hn
  exact (form_positive (h.skew (h.image_le ha hx)) hn).ne' (orthogonal hx hz)

omit [FiniteDimensional ℝ E] in
theorem Plane.nonzero_image (h : Plane T) (ha : A ∈ T) (hn : A ≠ 0) :
    ∃ X ∈ image T A, X ≠ 0 := by
  by_contra! hh
  exact hn (h.center ha (fun Y hy => hh _ (in_image A hy)))

end DependentRotations.Mixing.Single
