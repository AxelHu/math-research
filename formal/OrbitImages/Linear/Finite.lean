import OrbitImages.Linear.Uniform
import OrbitImages.Linear.Growth
import Mathlib.Topology.Separation.Connected

/-! A compact group has a finite image on the entire subspace fixed
by its identity component. The group itself may have infinitely many
components. -/

open Set Filter Topology

namespace OrbitLinear.Action

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [CompactSpace G] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] (A : Action G E)

theorem finite_restriction :
    (range fun g : G => fun x : A.fixed => A.app g (x : E)).Finite := by
  have hl : IsLocallyConstant (fun g : G => fun x : A.fixed => A.app g (x : E)) := by
    apply (IsLocallyConstant.iff_eventually_eq _).2
    intro g
    have ht : Tendsto (fun k : G => g⁻¹*k) (𝓝 g) (𝓝 1) := by
      simpa using (continuous_const.mul continuous_id :
        Continuous (fun k : G => g⁻¹*k)).tendsto g
    filter_upwards [ht.eventually A.small_on_fixed] with k hk
    funext x
    have h := A.trivial_of_small_powers _ hk x.property
    calc
      A.app k (x : E) = A.app (g*(g⁻¹*k)) (x : E) := by rw [mul_inv_cancel_left]
      _ = A.app g (x : E) := by rw [A.mul, h]
  exact hl.range_finite

omit [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [FiniteDimensional ℝ E] in
theorem fixed_of_finite {x : E} (hf : (range fun g : G => A.app g x).Finite) :
    x ∈ A.fixed := by
  let f (g : G) := A.app g x
  have hp : IsPreconnected (f '' connectedComponent 1) :=
    isPreconnected_connectedComponent.image _ (A.cont_at x).continuousOn
  have hu : (f '' connectedComponent 1).Subsingleton := by
    by_contra! h
    exact (hp.infinite_of_nontrivial h) (hf.subset (image_subset_range _ _))
  intro g hg
  exact hu (mem_image_of_mem f hg) ⟨1, mem_connectedComponent, A.unit x⟩

theorem finite_iff_fixed (x : E) :
    (range fun g : G => A.app g x).Finite ↔ x ∈ A.fixed := by
  refine ⟨A.fixed_of_finite, fun hx => ?_⟩
  apply (A.finite_restriction.image (fun f => f ⟨x,hx⟩)).subset
  rintro _ ⟨g,rfl⟩
  exact ⟨_, ⟨g,rfl⟩, rfl⟩

end OrbitLinear.Action
