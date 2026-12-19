import ResonantClocks.CanonicalObservation

/-! When the observed dimension equals the row rank, a tight proper
test obstructs strictness exactly when its cost is smaller than its
codimension. Equality at a full-cost test is harmless. -/
noncomputable section
namespace ResonantClocks.LabelTests
open Module

variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
    {H : Set (Y →ₗ[ℝ] Y)} {h : Submodule ℝ Y → ℝ}
    {Z : Type*} [AddCommGroup Z] [Module ℝ Z]

theorem restricted_nullity (P : Y →ₗ[ℝ] Z) (U : Submodule ℝ Y) :
    finrank ℝ (U.map P) + finrank ℝ ↥(U ⊓ P.ker) = finrank ℝ U := by
  have hp := (P.domRestrict U).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict] at hp
  rw [← Submodule.map_comap_subtype,Submodule.finrank_map_subtype_eq]
  exact hp

/-- Dimension of the extra rows that preserve the price, modulo the
rows already present. The identity also holds below full dimension. -/
theorem free_row_count (P : Y →ₗ[ℝ] Z) {U : Submodule ℝ Y} {d : ℝ}
    (hu : (finrank ℝ (U.map P) : ℝ) + h U = d) :
    (finrank ℝ P.ker : ℝ) - finrank ℝ ↥(U ⊓ P.ker) =
      (finrank ℝ Y : ℝ) - finrank ℝ U - h U - (finrank ℝ P.range - d) := by
  have hh : (finrank ℝ (U.map P) : ℝ) + finrank ℝ ↥(U ⊓ P.ker) = finrank ℝ U :=
    by exact_mod_cast restricted_nullity P U
  have he : (finrank ℝ P.range : ℝ) + finrank ℝ P.ker = finrank ℝ Y :=
    by exact_mod_cast P.finrank_range_add_finrank_ker
  linarith only [hh,he,hu]

theorem full_cost (P : Y →ₗ[ℝ] Z) {U : Submodule ℝ Y}
    (hu : (finrank ℝ (U.map P) : ℝ) + h U = finrank ℝ P.range) :
    P.ker ≤ U ↔ h U = (finrank ℝ Y : ℝ) - finrank ℝ U := by
  have he := free_row_count (h := h) P hu
  constructor
  · intro hle
    rw [inf_eq_right.mpr hle] at he
    linarith only [he]
  · intro eq
    have hd : (finrank ℝ ↥(U ⊓ P.ker) : ℝ) = finrank ℝ P.ker := by linarith only [he,eq]
    exact inf_eq_right.mp (Submodule.eq_of_le_of_finrank_eq inf_le_right
      (Nat.cast_injective (R := ℝ) hd))

theorem strict_cost (P : Y →ₗ[ℝ] Z) (e : (Y →ₗ[ℝ] ℝ) → ℝ)
    (ha : attains H (fun V => (finrank ℝ (V.map P) : ℝ) + h V) (finrank ℝ P.range))
    (hb : ∀ L, attains H (fun V => (finrank ℝ (V.map (P.prod L)) : ℝ) + h V) (e L))
    {U : Submodule ℝ Y}
    (hc : leastKernel H (fun V => (finrank ℝ (V.map P) : ℝ) + h V) (finrank ℝ P.range) U) :
    (∀ L : Y →ₗ[ℝ] ℝ, ¬ P.ker ≤ L.ker → (finrank ℝ P.range : ℝ) < e L) ↔
      h U = (finrank ℝ Y : ℝ) - finrank ℝ U :=
  (strict_iff P e ha hb hc).trans (full_cost (h := h) P hc.2.1)

end ResonantClocks.LabelTests
