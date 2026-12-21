import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Dimension restrictions for a linear family of endomorphisms whose nonzero
parameters give injective endomorphisms. -/

namespace SmoothDissonance.NormalRanks

section Algebra
variable {K U V : Type*} [Field K]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]

/-- Evaluating the family on any fixed nonzero vector embeds parameter space. -/
theorem evaluation_injective (S : U →ₗ[K] (V →ₗ[K] V))
    (hS : ∀ u : U, u ≠ 0 → Function.Injective (S u))
    {x : V} (hx : x ≠ 0) : Function.Injective (S.flip x) := by
  apply (injective_iff_map_eq_zero _).2
  intro u hu
  by_contra h
  apply hx
  apply hS u h
  simpa only [map_zero] using hu

/-- No topology is needed for the general dimension bound. -/
theorem finrank_le [FiniteDimensional K V] [Nontrivial V]
    (S : U →ₗ[K] (V →ₗ[K] V))
    (hS : ∀ u : U, u ≠ 0 → Function.Injective (S u)) :
    Module.finrank K U ≤ Module.finrank K V := by
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  exact LinearMap.finrank_le_finrank_of_injective (evaluation_injective S hS hx)

end Algebra

section Real
variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- In odd target dimension a nonsingular real family has at most one parameter. -/
theorem finrank_le_one_of_odd (S : U →ₗ[ℝ] (V →ₗ[ℝ] V))
    (hS : ∀ u : U, u ≠ 0 → Function.Injective (S u)) (hodd : Odd (Module.finrank ℝ V)) :
    Module.finrank ℝ U ≤ 1 := by
  classical
  by_contra! hdim
  let d : U → ℝ := fun u => LinearMap.det (S u)
  let T : U →ₗ[ℝ] (V →L[ℝ] V) :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp S
  have hc : Continuous d :=
    ContinuousLinearMap.continuous_det.comp T.continuous_of_finiteDimensional
  let A : Set U := ({0} : Set U)ᶜ
  have hA : IsConnected A :=
    isConnected_compl_singleton_of_one_lt_rank (Module.one_lt_rank_of_one_lt_finrank hdim) 0
  obtain ⟨u, hu⟩ := hA.nonempty
  have hu' : u ≠ 0 := hu
  have hn : -u ∈ A := neg_ne_zero.mpr hu'
  have hop : d (-u) = -d u := by
    change LinearMap.det (S (-u)) = -LinearMap.det (S u)
    rw [map_neg, ← neg_one_smul ℝ (S u), LinearMap.det_smul, hodd.neg_one_pow, neg_one_mul]
  have hz : (0 : ℝ) ∈ d '' A := by
    rcases le_total (d u) 0 with h | h
    · exact hA.isPreconnected.intermediate_value hu hn hc.continuousOn
        ⟨h, hop.symm ▸ neg_nonneg.mpr h⟩
    · exact hA.isPreconnected.intermediate_value hn hu hc.continuousOn
        ⟨hop.symm ▸ neg_nonpos.mpr h, h⟩
  obtain ⟨z, hza, hz⟩ := hz
  exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hz) (LinearMap.ker_eq_bot.mpr (hS z hza))

end Real
end SmoothDissonance.NormalRanks
