import DependentRotations.WeakConnectedDerived

/-!
# The algebraic derived group is closed and perfect
-/

noncomputable section
namespace DependentRotations.Mixing.Two
open Single
open Topology
open scoped commutatorElement

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "Op" => E →L[ℝ] E

variable {K : Type*} [Group K] (ρ : K →* (E ≃ₗᵢ[ℝ] E))

variable [FiniteDimensional ℝ E] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]

local notation "H" => closedDerived K

theorem derived_perfect (hc : ∀ y, Continuous fun g : K => ρ g y)
    (hf : Set.InjOn ρ (H : Set K)) : ⁅H,H⁆ = H := by
  let C := (⁅H,H⁆ : Subgroup K).comap (H).subtype
  obtain ⟨_,η,_,he,h⟩ := exact_pair ρ hc hf
  obtain ⟨a,b,_,hp⟩ := h η he le_rfl
  have ht : Continuous (rotationOp ρ) :=
    continuous_rotationOp ρ (stdOrthonormalBasis ℝ E) (θ := id) hc
  have hd : Continuous (fun x : H => rotationDist ρ x.val 1) :=
    ((ht.comp continuous_subtype_val).sub continuous_const).norm
  have ho : IsOpen (C : Set H) := by
    apply C.isOpen_of_mem_nhds (g := 1)
    have hm : {x : H | rotationDist ρ x.val 1 < η^2} ∈ 𝓝 (1 : H) := by
      apply (isOpen_lt hd continuous_const).mem_nhds
      change rotationDist ρ 1 1 < η^2
      rw [(rotation_bracket_distance ρ).diag]
      positivity
    apply Filter.mem_of_superset hm
    intro x hx
    obtain ⟨u,v,_,rfl⟩ := hp x (le_of_lt hx)
    exact (⁅H,H⁆ : Subgroup K).mul_mem
      (Subgroup.commutator_mem_commutator a.property u.property)
      (Subgroup.commutator_mem_commutator b.property v.property)
  haveI : ConnectedSpace H := closedDerived_connected
  have hu : (C : Set H) = Set.univ :=
    (show IsClopen (C : Set H) from ⟨C.isClosed_of_isOpen ho,ho⟩).eq_univ
      ⟨1,C.one_mem⟩
  apply le_antisymm (Subgroup.commutator_le_self _)
  intro x hx
  exact (show (⟨x,hx⟩ : H) ∈ (C : Set H) by rw [hu]; trivial)

theorem derived_eq_closure (hc : ∀ y, Continuous fun g : K => ρ g y)
    (hf : Set.InjOn ρ (H : Set K)) : componentDerived K = H := by
  have ht : H ≤ Subgroup.connectedComponentOfOne K :=
    (componentDerived K).topologicalClosure_minimal (Subgroup.commutator_le_self _)
      isClosed_connectedComponent
  have he : ⁅H,H⁆ ≤ componentDerived K := by
    apply Subgroup.commutator_le.mpr
    intro x hx y hy
    exact Subgroup.commutator_mem_commutator (ht hx) (ht hy)
  rw [derived_perfect ρ hc hf] at he
  exact le_antisymm (componentDerived K).le_topologicalClosure he

theorem derived_closed (hc : ∀ y, Continuous fun g : K => ρ g y)
    (hf : Set.InjOn ρ (H : Set K)) : IsClosed (componentDerived K : Set K) := by
  rw [derived_eq_closure ρ hc hf]
  exact (componentDerived K).isClosed_topologicalClosure

end DependentRotations.Mixing.Two
