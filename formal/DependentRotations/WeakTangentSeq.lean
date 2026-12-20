import DependentRotations.WeakTangentNet

/-!
# The real tangent span and its defining sequences
-/

noncomputable section
namespace DependentRotations.Mixing
open Filter Topology

variable {V I : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {f : I → V} {X : V}

theorem limitDirection_seq (hX : X ∈ limitDirections f) :
    ∃ u : ℕ → I, (∀ i, 0 < ‖f (u i)‖) ∧
      Tendsto (fun i => ‖f (u i)‖) atTop (𝓝 0) ∧
      Tendsto (fun i => unitDirection (f (u i))) atTop (𝓝 X) := by
  obtain ⟨r,_,hr,hr'⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose u hp hu hv using fun i => hX _ (hr i)
  exact ⟨u,hp,squeeze_zero (fun i => (hp i).le) (fun i => (hu i).le) hr',
    tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      (fun i => (hv i).le) hr')⟩

theorem limitDirection_of_seq {u : ℕ → I} (hp : ∀ i, 0 < ‖f (u i)‖)
    (hu : Tendsto (fun i => ‖f (u i)‖) atTop (𝓝 0))
    (hX : Tendsto (fun i => unitDirection (f (u i))) atTop (𝓝 X)) :
    X ∈ limitDirections f := by
  intro ε he
  obtain ⟨i,hi,hj⟩ := (((tendsto_order.mp hu).2 _ he).and
    ((Metric.tendsto_nhds.mp hX) _ he)).exists
  exact ⟨u i,hp _,hi,by simpa only [dist_eq_norm] using hj⟩

variable {K E : Type*} [Group K] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (ρ : K →* (E ≃ₗᵢ[ℝ] E)) (H : Subgroup K)

def tangentPlane := Submodule.span ℝ (tangentUnits ρ H)

theorem displacement_inverse_norm (x : K) :
    ‖displacement ρ x⁻¹‖ = ‖displacement ρ x‖ := by
  rw [displacement_norm,displacement_norm]
  simpa only [inv_one] using (rotation_bracket_distance ρ).inv_eq x 1

theorem rotation_tendsto_one {g : ℕ → K}
    (h : Tendsto (fun n => ‖displacement ρ (g n)‖) atTop (𝓝 0)) :
    Tendsto (fun n => rotationOp ρ (g n)) atTop (𝓝 1) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr h

end DependentRotations.Mixing
