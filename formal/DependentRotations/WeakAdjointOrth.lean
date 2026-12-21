import DependentRotations.WeakAdjointInverse

/-!
# Orthogonality identities for the adjoint splitting
-/

noncomputable section
namespace DependentRotations.Mixing.Single

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "Op" => E →L[ℝ] E

variable {T : Submodule ℝ (E →L[ℝ] E)} {A B X Y Z : E →L[ℝ] E}
variable {P : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E)}

theorem Splitting.form_left (s : Splitting T A P)
    (hx : X ∈ T) (hy : Y ∈ T) : form (P X) (P Y) = form (P X) Y := by
  have hz := orthogonal (s.residue hy) (s.central hx)
  rw [form_comm,map_sub,sub_eq_zero] at hz
  exact hz.symm

theorem Splitting.increment (s : Splitting T A P) (hx : X ∈ T) (hy : Y ∈ T)
    (hm : form (P X) (P X) ≤ form (P Y) (P Y)) :
    0 ≤ 2 * form (P X) (Y-X) + form (P (Y-X)) (P (Y-X)) := by
  simp only [map_sub,LinearMap.sub_apply]
  rw [form_comm (P Y) (P X),s.form_left hx hy,s.form_left hx hx]
  rw [s.form_left hx hx] at hm
  linarith

variable [FiniteDimensional ℝ E]

theorem Splitting.kill (s : Splitting T A P) (h : Plane T) (r : Regular T A)
    (hb : B ∈ T) (hc : adj A B = 0) (hx : X ∈ image T B) : P X = 0 := by
  have ht := h.image_le hb hx
  by_contra hn
  have hp := form_positive (h.skew (s.mem ht)) hn
  rw [s.form_left ht ht,form_comm,orthogonal hx (r.2 B hb (P X) (s.mem ht) hc (s.central ht))] at hp
  exact hp.false

theorem Splitting.mixed (s : Splitting T A P) (h : Plane T) (r : Regular T A)
    (hz : Z ∈ T) (hc : adj (P Z) Z = 0) (hy : Y ∈ image T (P Z)) :
    P (adj Y Z) = 0 := by
  rw [adj_swap,map_neg]
  rw [s.kill h r (s.mem hz) (s.central hz) (h.stable_image hz hc hy),neg_zero]

end DependentRotations.Mixing.Single
