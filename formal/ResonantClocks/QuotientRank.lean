import ResonantClocks.FreeObservations
import ResonantClocks.FreeRows
import ResonantClocks.AnalyticFactor

/-! Adding an actual quotient map converts the restricted rank to a
usual rank. Any linear realization of the quotient is allowed. -/
noncomputable section
namespace ResonantClocks.LabelTests
open Module Filter Topology ResonantClocks.LabelPrice ResonantClocks.GenericRank
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
    {Ω : Set X}

theorem realize_quotient (V : Submodule ℝ X) :
    ∃ L : X →L[ℝ] X, L.ker = V := by
  obtain ⟨R,hR⟩ := V.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr V.subtype_injective)
  let L := LinearMap.id (M := X) (R := ℝ) - V.subtype.comp R
  refine ⟨L.toContinuousLinearMap,?_⟩
  ext x
  change x - ↑(R x) = 0 ↔ x ∈ V
  rw [sub_eq_zero]
  constructor
  · intro h
    exact h.symm ▸ (R x).property
  · intro h
    exact congrArg Subtype.val (LinearMap.congr_fun hR (⟨x,h⟩ : V)).symm

omit [FiniteDimensional ℝ Y] [FiniteDimensional ℝ Z] [FiniteDimensional ℝ T] in
theorem append_rank (D : X →L[ℝ] Z) (L : X →L[ℝ] T) (e : Y ≃ₗ[ℝ] X)
    (U : Submodule ℝ Y) (hl : L.ker = U.map e.toLinearMap) :
    finrank ℝ (D.prod L).range + finrank ℝ U =
      finrank ℝ X + finrank ℝ (U.map (D.toLinearMap.comp e.toLinearMap)) := by
  have hj := (D.toLinearMap.prod L.toLinearMap).finrank_range_add_finrank_ker
  rw [LinearMap.ker_prod,inf_comm] at hj
  have hn := restricted_nullity D.toLinearMap L.ker
  rw [Submodule.map_comp,← hl]
  have hdim : finrank ℝ L.ker = finrank ℝ U := by
    rw [hl]
    exact e.finrank_map_eq U
  change finrank ℝ (D.toLinearMap.prod L.toLinearMap).range + _ = _
  omega

omit [FiniteDimensional ℝ X] in
theorem regular_near (ho : IsOpen Ω)
    (P : X → Y →ₗ[ℝ] Z) (hp : ∀ y, AnalyticOnNhd ℝ (fun x => P x y) Ω)
    (U : Submodule ℝ Y) {x : X} (hx : x ∈ Ω)
    (hr : finrank ℝ (U.map (P x)) = peakRank Ω P U) :
    ∀ᶠ y in 𝓝 x, y ∈ Ω ∧ finrank ℝ (U.map (P y)) = peakRank Ω P U := by
  obtain ⟨f,hf,he,hm⟩ := analytic_minor (fun x => (P x).domRestrict U)
    (fun y => hp y.val) x
  have hn : f x ≠ 0 := he.trans_ne one_ne_zero
  filter_upwards [ho.eventually_mem hx,(hf x hx).continuousAt.eventually_ne hn] with y hy hy'
  have h := hm y hy'
  rw [LinearMap.range_domRestrict,LinearMap.range_domRestrict,hr] at h
  exact ⟨hy,le_antisymm (rank_le_peak P U hy) h⟩

end ResonantClocks.LabelTests
