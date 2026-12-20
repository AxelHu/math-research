import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

/-! A finite-dimensional lower rank bound is stable under continuous
deformations of the source subspace. The linear map is fixed and
the deformations need only track vectors of the limiting plane. -/

noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace ConditionalPowers.OriginalReturnInformation

variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [TopologicalSpace Z]

theorem rank_stable (W : Z → Submodule ℝ X) (L : X →L[ℝ] Y) (p : Z)
    (vary : ∀ v ∈ W p, ∃ f : Z → X, Continuous f ∧ f p = v ∧ ∀ q, f q ∈ W q) :
    ∀ᶠ q in 𝓝 p, Module.finrank ℝ ((W p).map L.toLinearMap) ≤
      Module.finrank ℝ ((W q).map L.toLinearMap) := by
  let D := (W p).map L.toLinearMap
  let e := Module.finBasis ℝ D
  have take (j) : ∃ v ∈ W p, L v = (e j : Y) := (e j).property
  choose v hv he using take
  choose f hf hp inside using fun j => vary _ (hv j)
  let g := fun q j => L (f j q)
  have cont : Continuous g := continuous_pi fun j => L.continuous.comp (hf j)
  have at_p : g p = D.subtype ∘ e := funext fun j => by
    change L (f j p) = (e j : Y)
    rw [hp,he]
  have li : LinearIndependent ℝ (g p) := by
    rw [at_p]
    exact e.linearIndependent.map' D.subtype (LinearMap.ker_eq_bot.mpr D.subtype_injective)
  filter_upwards [(cont.tendsto p).eventually li.eventually] with q hq
  let E := (W q).map L.toLinearMap
  let u := fun j => (⟨g q j, f j q, inside j q, rfl⟩ : E)
  have independent : LinearIndependent ℝ u := by
    exact LinearIndependent.of_comp E.subtype (show LinearIndependent ℝ (E.subtype ∘ u) from hq)
  simpa only [Fintype.card_fin] using independent.fintype_card_le_finrank

end ConditionalPowers.OriginalReturnInformation
