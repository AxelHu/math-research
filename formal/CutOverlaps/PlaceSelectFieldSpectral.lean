import CutOverlaps.PlaceSelectFieldExtend
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

noncomputable section
open Set Filter
open scoped Classical
namespace CutOverlaps.PlaceSelect.FieldTools

open Cardinal

/-- A countable ring representation in a complete ultrametric field
extends, as far as its absolute value is concerned, to all of ℂ. -/
theorem transport {R K : Type} [CommRing R] [IsDomain R] [Countable R]
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (u : R →+* ℂ) (v : R →+* K) (hu : Function.Injective u) (hv : Function.Injective v) :
    ∃ a : AbsoluteValue ℂ ℝ, IsNonarchimedean a ∧ ∀ x, a (u x) = ‖v x‖ := by
  let L := AlgebraicClosure K
  let j := algebraMap K L
  have size : 𝔠 ≤ #L := (continuum_le_cardinal_of_nontriviallyNormedField K).trans
    (mk_le_of_injective j.injective)
  obtain ⟨σ,eq⟩ := extend size u (j.comp v) hu (j.injective.comp hv)
  letI : NormedField L := spectralNorm.normedField K L
  refine ⟨(NormedField.toAbsoluteValue L).comp σ.injective,?_,?_⟩
  · intro x y
    change spectralNorm K L (σ (x+y)) ≤ _
    rw [map_add]
    exact isNonarchimedean_spectralNorm (σ x) (σ y)
  intro x
  change spectralNorm K L (σ (u x)) = _
  rw [eq]
  exact spectralNorm_extends (K:=K) (L:=L) (v x)

end CutOverlaps.PlaceSelect.FieldTools
