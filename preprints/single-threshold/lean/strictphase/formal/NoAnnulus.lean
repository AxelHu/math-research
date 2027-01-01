import AffineLevels
import RankOneLimit

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Irreducible

variable {V I : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

variable [FiniteDimensional ℝ V] {T : I → V →ₗ[ℝ] V}

/-- A strongly irreducible action with a rank-one limit cannot preserve a
    nonempty closed set bounded above and away from zero. -/
theorem no_annulus (dim : 1 < Module.finrank ℝ V) (hs : Strong T)
    (pr : RankOneLimit T) {X : Set V} (h : Annulus X)
    (inv : ∀ i, Set.MapsTo (T i) X X) : False := by
  obtain ⟨f,z,hf,hz,hR⟩ := actual_limit h inv hs pr
  let Y := {v | ∃ B : V →ₗ[ℝ] V, Set.MapsTo B X X ∧ v = B z}
  have start : z ∈ Y := ⟨LinearMap.id, fun _ hx => hx,rfl⟩
  have stable (i : I) : Set.MapsTo (T i) Y Y := by
    rintro _ ⟨B,hB,rfl⟩
    exact ⟨(T i).comp B, fun _ hx => inv i (hB hx),rfl⟩
  refine hs.no_levels dim hf stable start hz (c := 1) ?_
  rintro _ ⟨B,hB,rfl⟩
  obtain ⟨x,hx⟩ := h.nonempty
  have hRB : Set.MapsTo ((f.smulRight z).comp B) X X := fun _ ht => hR (hB ht)
  apply h.unit hRB (hR hx)
  simp only [LinearMap.comp_apply, LinearMap.smulRight_apply, map_smul, smul_smul]
  rw [mul_comm]

end Irreducible
end FlagRecovery.Barrier
