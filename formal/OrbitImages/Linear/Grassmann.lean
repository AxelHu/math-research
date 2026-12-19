import OrbitImages.Linear.Conjugation

/-! The finite-orbit criterion for the actual subspace action. The
domains include every dimension, including zero and full dimension. -/

noncomputable section
open Set

namespace OrbitLinear

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [CompactSpace G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

def stable (u : G →* Orth E) (V : Submodule ℝ E) : Prop :=
  ∀ g ∈ connectedComponent (1 : G), rotate (u g) V = V

theorem finite_simultaneous (u : G →* Orth E) (hc : Continuous u) :
    (range fun g : G => fun V : {V // stable u V} => rotate (u g) V.val).Finite := by
  let A := conjugation u hc
  let lift (V : {V // stable u V}) : A.fixed :=
    ⟨V.val.starProjection, (invariant_iff u hc V.val).2 V.property⟩
  let read (f : A.fixed → (E →L[ℝ] E)) (V : {V // stable u V}) :=
    (f (lift V)).toLinearMap.range
  apply (A.finite_restriction.image read).subset
  rintro _ ⟨g,rfl⟩
  refine ⟨_, ⟨g, rfl⟩, ?_⟩
  funext V
  change ((conjugation u hc).app g V.val.starProjection).toLinearMap.range = _
  rw [conjugate_projection, Submodule.range_starProjection]

theorem subspace_orbit_iff (u : G →* Orth E) (hc : Continuous u) (V : Submodule ℝ E) :
    (range fun g : G => rotate (u g) V).Finite ↔ stable u V := by
  constructor
  · intro hf
    apply (invariant_iff u hc V).1
    apply (conjugation u hc).fixed_of_finite
    apply (hf.image (fun W => W.starProjection)).subset
    rintro _ ⟨g,rfl⟩
    exact ⟨_, ⟨g,rfl⟩, (conjugate_projection u hc g V).symm⟩
  · intro hv
    apply ((finite_simultaneous u hc).image (fun f => f ⟨V,hv⟩)).subset
    rintro _ ⟨g,rfl⟩
    exact ⟨_, ⟨g,rfl⟩, rfl⟩

theorem rotations_iff {ι : Type*} (u : ι → Orth E) (V : Submodule ℝ E) :
    (range fun g : rotations u => V.map g.val.val.toLinearMap).Finite ↔
      ∀ g ∈ connectedComponent (1 : rotations u), V.map g.val.val.toLinearMap = V := by
  letI := compact_rotations u
  exact subspace_orbit_iff (rotations u).subtype continuous_subtype_val V

end OrbitLinear
