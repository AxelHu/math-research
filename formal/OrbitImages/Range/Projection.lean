import OrbitImages.Range.Observed
import OrbitImages.Range.Slack

/-! In the geometric application the state is a kernel. Projection
is onto its orthogonal complement. The resulting path coefficients
are the actual three column ranks of these quotient maps. -/

noncomputable section
open Module OrbitLinear OrbitFlags OrbitImages.ConnectedRank
open scoped InnerProductSpace

namespace OrbitRange

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

def projection (W : Submodule ℝ E) : E →ₗ[ℝ] E := Wᗮ.starProjection.toLinearMap

theorem kernel_projection (W : Submodule ℝ E) : (projection W).ker = W := by
  rw [projection,Submodule.ker_starProjection, Submodule.orthogonal_orthogonal]

theorem projected_rank (W A : Submodule ℝ E) :
    finrank ℝ (A.map (projection W)) + finrank ℝ (W ⊓ A : Submodule ℝ E) = finrank ℝ A := by
  have e := ((projection W).domRestrict A).finrank_range_add_finrank_ker
  have h := (Submodule.equivMapOfInjective A.subtype A.subtype_injective
    (W.comap A.subtype)).finrank_eq
  rw [Submodule.map_comap_eq,Submodule.range_subtype,inf_comm] at h
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,kernel_projection,h] at e
  exact e

theorem column_rank (W A : Submodule ℝ E) :
    (finrank ℝ (A.map (projection W)) : ℝ) =
    (subrank E).dim A - (subrank E).dim (W ⊓ A) := by
  apply eq_sub_of_add_eq
  change (finrank ℝ (A.map (projection W)) : ℝ) + finrank ℝ (W ⊓ A : Submodule ℝ E) =
    finrank ℝ A
  exact_mod_cast projected_rank W A

theorem column_formula {ι : Type*} {S : Sym (subrank E) ι} {s : ℝ}
    {p : Trial (Submodule ℝ E)} (hp : Across S s p.a p.b) (u : ℝ) (W : Submodule ℝ E) :
    let θ := fraction s (finrank ℝ p.a) (finrank ℝ p.b)
    Model.quotient (subrank E) s p u W =
      (1-u) * ((1-θ) * finrank ℝ (p.a.map (projection W)) +
        θ * finrank ℝ (p.b.map (projection W))) + u * finrank ℝ (projection W).range := by
  intro θ
  rw [← Submodule.map_top (projection W), column_rank, column_rank, column_rank, inf_top_eq]
  have he := (weights hp.low hp.high).2.2
  unfold Model.quotient pair interp
  congr 2
  change s - ((1-θ) * (subrank E).dim (W ⊓ p.a) + θ * (subrank E).dim (W ⊓ p.b)) = _
  change (1-θ) * (subrank E).dim p.a + θ * (subrank E).dim p.b = s at he
  linarith

end OrbitRange
