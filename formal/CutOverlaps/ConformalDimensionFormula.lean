import CutOverlaps.ConformalIntrinsic
import CutOverlaps.ConformalSpectrum
import CutOverlaps.ConformalTesting

/-! Exact products on the smallest sphere. The stationary measure,
the dimensions of the entire attractor and the low-order spectrum
are derived from the original maps. The code for all lengths is
`OpenFamily.all_lengths`. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts Module MeasureTheory
open scoped Classical
namespace CutOverlaps.Lorentz

universe v
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {Ω : Set E} {o : E}

theorem stationary_formula : StationaryFormula Ω o := by
  intro I _ _ _ _ f q ho h moves p hp
  apply q.reduce_measure ho rfl moves h p
  intro W ne g D t a ha span free
  letI bo : BorelSpace W := inferInstanceAs (BorelSpace {x : E // x ∈ W})
  exact (@Core.full_measure I W _ _ D g a _ _ _ _ _ bo t ha _ ne p hp span free).pointwise

variable [Nontrivial E] {A : Type v} [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] {g : A → Option E → Option E}
    (family : OpenFamily Ω g) (ho : o ∈ Ω) (moves : ¬ ∃ p : Option E, ∀ i, g i p = p)

include family ho moves

/-- The measure and set formulas when the spherical span is full. -/
theorem OpenFamily.full_dimension (span : hull (attractor g o) = ⊤) :
    FullConclusion g o :=
  family.full_conclusion stationary_formula ho moves span

/-- The intrinsic measure, set and low-order formulas in arbitrary spherical span. -/
theorem OpenFamily.intrinsic_dimension : IntrinsicConclusion Ω g o :=
  family.intrinsic_conclusion stationary_formula ho moves

end CutOverlaps.Lorentz
end
