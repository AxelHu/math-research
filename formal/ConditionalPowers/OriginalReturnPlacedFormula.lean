import ConditionalPowers.OriginalReturnRankChange
import ConditionalPowers.OriginalReturnImageValue

/-! Restriction and placement are internal. The external formula here
is on a restricted system before any placement, and only needs domains
that already contain the entire original attractor. -/

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Classical
namespace ConditionalPowers.OriginalReturnProducts.Sources
open OriginalSourceFamilies OriginalReturnCarrier OriginalReturnClass
open ResonantClocks.Resonance

variable {F Y : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y] {S : Sources F}

omit [BorelSpace Y] [NormedSpace ℝ Y] [NormedAddCommGroup Y] in
theorem Family.raw_eq (B : S.Family S.labels) {w : S.Tuple} {O : Set F}
    (hw : S.Fits S.labels O w) (ou : IsOpen O)
    {G : F → Y} (mg : Measurable G) :
    (unit (B.realized w).member).raw O G =
      B.bare.base.inSpace.map (G ∘ (S.action w).move) := by
  let T := B.bare.base
  let f := (S.action w).move
  have all : ∀ᵐ x ∂T.raw, x ∈ T.e ⁻¹' (f ⁻¹' O) := by
    apply (ae_map_iff T.continuous.measurable.aemeasurable
      ((ou.preimage f.continuous).preimage T.e.continuous).measurableSet).mpr
    exact Eventually.of_forall fun z => hw.2 (B.raw_inside z)
  change (T.raw.restrict (T.e ⁻¹' (f ⁻¹' O))).map ((G ∘ f) ∘ T.e) =
    T.inSpace.map (G ∘ f)
  rw [Measure.restrict_eq_self_of_ae_mem all,Base.inSpace,
    Measure.map_map (mg.comp f.measurable) T.e.continuous.measurable]

namespace Axes

def Formula (A : S.Axes) (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [MeasurableSpace Y] : Prop :=
  ∀ B : S.Family S.labels, S.Admissible B →
    (∀ i j : S.I, i ≠ j → ¬ ∀ a b, Ratio ((B.word i a).time) ((B.word j b).time)) →
    ∀ U : Set F, IsOpen U → IsPreconnected U → S.X ⊆ U →
    ∀ G : F → Y, Measurable G → AnalyticOnNhd ℝ G U →
      FibreMeasure.exactLocal (B.bare.base.inSpace.map G) (A.price U G B)

omit [BorelSpace Y] in
theorem placed_formula (A : S.Axes) (sep : S.Separated) (formula : A.Formula Y)
    {O : Set F} (ou : IsOpen O) (conn : IsPreconnected O)
    {G : F → Y} (mg : Measurable G) (an : AnalyticOnNhd ℝ G O)
    (w : S.Tuple) (hw : S.Fits S.labels O w)
    (B : S.Family S.labels) (ok : S.Admissible B) :
    FibreMeasure.exactLocal ((unit (B.realized w).member).raw O G) (A.price O G B) := by
  let f := (S.action w).move
  have cn : IsPreconnected (f ⁻¹' O) := by
    rw [← f.image_symm]
    exact conn.image _ f.symm.continuous.continuousOn
  have ana : AnalyticOnNhd ℝ (G ∘ f) (f ⁻¹' O) :=
    fun x hx => (an (f x) hx).comp ((S.action w).forward x)
  have given := formula B ok (fun _ _ h => B.distinct sep h) (f ⁻¹' O)
    (ou.preimage f.continuous) cn hw.2 (G ∘ f) (mg.comp f.measurable) ana
  rw [B.raw_eq hw ou mg,← A.price_change hw an]
  exact given

end Axes
end ConditionalPowers.OriginalReturnProducts.Sources
