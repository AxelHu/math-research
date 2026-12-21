import DependentRotations.WeakAdjointImage

/-!
# A maximal-rank bracket map has an abelian kernel
-/

noncomputable section
namespace DependentRotations.Mixing.Single
open Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "Op" => E →L[ℝ] E

variable {T : Submodule ℝ (E →L[ℝ] E)} {A B X Y Z : E →L[ℝ] E}

def Regular (T : Submodule ℝ Op) (A : Op) : Prop :=
  A ∈ T ∧ ∀ X ∈ T, ∀ Y ∈ T, adj A X = 0 → adj A Y = 0 → adj X Y = 0

variable [FiniteDimensional ℝ E]

theorem Plane.regular (h : Plane T) : ∃ A, Regular T A := by
  classical
  let ranks := Set.range (fun x : T => finrank ℝ (image T x.val))
  have hne : ranks.Nonempty := Set.range_nonempty _
  have hb : BddAbove ranks := by
    refine ⟨finrank ℝ Op,?_⟩
    rintro _ ⟨x,rfl⟩
    exact Submodule.finrank_le _
  obtain ⟨a,ha⟩ := Nat.sSup_mem hne hb
  refine ⟨a.val,a.property,?_⟩
  intro U hu V hv hU hV
  have hr (t : ℝ) : finrank ℝ (((adj a.val).domRestrict T) +
      t • ((adj U).domRestrict T)).range ≤ finrank ℝ (image T a.val) := by
    rw [show ((adj a.val).domRestrict T) + t • ((adj U).domRestrict T) =
          (adj (a.val + t • U)).domRestrict T by
      apply LinearMap.ext
      intro x
      simp [LinearMap.domRestrict_apply]]
    apply le_trans (b := sSup ranks) _ ha.ge
    apply le_csSup hb
    exact ⟨⟨_,T.add_mem a.property (T.smul_mem t hu)⟩,rfl⟩
  have hi : adj U V ∈ image T a.val :=
    kernel_image _ _ hr ⟨V,hv⟩ hV
  exact h.image_zero a.property hi (by rw [jacobi,hU,hV,map_zero,LinearMap.zero_apply,map_zero,zero_add])

end DependentRotations.Mixing.Single
