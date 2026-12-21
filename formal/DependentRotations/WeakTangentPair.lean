import DependentRotations.WeakSinglePrecision

/-!
# Two tangent matrices with trivial common centralizer in the tangent plane
-/

noncomputable section
namespace DependentRotations.Mixing.Single
open Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "Op" => E →L[ℝ] E

variable {T : Submodule ℝ (E →L[ℝ] E)} {A B X Y Z : E →L[ℝ] E}

def central (T : Submodule ℝ Op) (A : Op) : Submodule ℝ Op := T ⊓ (adj A).ker

variable [FiniteDimensional ℝ E]

theorem Plane.pair (h : Plane T) :
    ∃ A ∈ T, ∃ B ∈ T, ∀ X ∈ T, adj A X = 0 → adj B X = 0 → X = 0 := by
  classical
  obtain ⟨A,r⟩ := h.regular
  let D := central T A
  let ranks := Set.range (fun x : T => finrank ℝ (image D x.val))
  have hne : ranks.Nonempty := Set.range_nonempty _
  have hb : BddAbove ranks := by
    refine ⟨finrank ℝ Op,?_⟩
    rintro _ ⟨x,rfl⟩
    exact Submodule.finrank_le _
  obtain ⟨b,hb'⟩ := Nat.sSup_mem hne hb
  refine ⟨A,r.1,b.val,b.property,?_⟩
  intro X hx hA hB
  apply h.center hx
  intro Y hy
  have hr (t : ℝ) : finrank ℝ (((adj b.val).domRestrict D) +
      t • ((adj Y).domRestrict D)).range ≤ finrank ℝ (image D b.val) := by
    rw [show ((adj b.val).domRestrict D) + t • ((adj Y).domRestrict D) =
          (adj (b.val + t • Y)).domRestrict D by
      apply LinearMap.ext
      intro x
      simp [LinearMap.domRestrict_apply]]
    apply le_trans (b := sSup ranks) _ hb'.ge
    apply le_csSup hb
    exact ⟨⟨_,T.add_mem b.property (T.smul_mem t hy)⟩,rfl⟩
  have hX : X ∈ D := ⟨hx,hA⟩
  have hi : adj Y X ∈ image D b.val :=
    kernel_image _ _ hr ⟨X,hX⟩ hB
  obtain ⟨Z,hz,he⟩ := image_iff.mp hi
  apply h.image_zero hx (in_image X hy)
  have hz' : adj X Z = 0 := r.2 X hx Z hz.1 hA hz.2
  rw [adj_swap X Y,← he,map_neg,jacobi,adj_swap X b.val,hB,hz']
  simp

end DependentRotations.Mixing.Single
