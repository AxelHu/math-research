import DependentRotations.WeakMomentRise

/-!
# A minimum satisfying the two variation conditions lies in the fixed image
-/

noncomputable section
namespace DependentRotations.Mixing.Single

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "Op" => E →L[ℝ] E

variable {T : Submodule ℝ (E →L[ℝ] E)} {A B X Y Z : E →L[ℝ] E}
variable {P : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E)}

variable [FiniteDimensional ℝ E]

theorem Splitting.zero_of_stationary (s : Splitting T A P) (h : Plane T) (r : Regular T A)
    (hz : Z ∈ T) (hc : adj (P Z) Z = 0)
    (h₂ : ∀ Y ∈ T, moment (P Z) Y Z ≤ form (P (adj Y Z)) (P (adj Y Z))) :
    P Z = 0 := by
  by_contra hn
  obtain ⟨U,_,hu⟩ := image_iff.mp (s.residue hz)
  obtain ⟨Y,hy,hp⟩ := h.positive_moment r.1 (s.mem hz) (s.central hz) hn U
  rw [hu,add_comm (P Z),sub_add_cancel] at hp
  have he := h₂ Y (h.image_le (s.mem hz) hy)
  rw [s.mixed h r hz hc hy,map_zero] at he
  exact hp.not_ge he

end DependentRotations.Mixing.Single
