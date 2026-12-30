module
public import PriceTriangle.Directions
public import PriceTriangle.Events
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Line families as finite incidence lists

A cut consists of a direction and a real threshold. Membership in a
singleton family is a union of two disjoint regions between graphs.
The line measure is the product of the direction measure and Lebesgue
measure on the threshold.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Triangle
open MeasureTheory

variable {Θ I : Type*} [MeasurableSpace Θ] {μ : Measure Θ}

theorem mass_region {a b : Θ → ℝ} (ha : Measurable a) (hb : Measurable b)
    (ia : Integrable a μ) (ib : Integrable b μ) :
    μ.prod volume (regionBetween a b Set.univ) =
      ENNReal.ofReal (∫ θ, max 0 (b θ - a θ) ∂μ) := by
  have hi : Integrable (fun θ => max 0 (b θ - a θ)) μ :=
    (integrable_zero Θ ℝ μ).sup (ib.sub ia)
  have hn : 0 ≤ᵐ[μ] (fun θ => max 0 (b θ - a θ)) :=
    Filter.Eventually.of_forall fun _ => le_max_left _ _
  rw [volume_regionBetween_eq_lintegral' ha hb MeasurableSet.univ,
    ofReal_integral_eq_lintegral_ofReal hi hn,Measure.restrict_univ]
  simp [ENNReal.ofReal_max]

/-- Cuts with the first vertex and the reading strictly on one side
and both other vertices strictly on the other. -/
def isolated (a b c s : Θ → ℝ) : Set (Θ × ℝ) :=
  regionBetween (a ⊔ s) (b ⊓ c) Set.univ ∪ regionBetween (b ⊔ c) (a ⊓ s) Set.univ

variable {a b c s : Θ → ℝ}

theorem isolated_measurable (ha : Measurable a) (hb : Measurable b)
    (hc : Measurable c) (hs : Measurable s) : MeasurableSet (isolated a b c s) :=
  (measurableSet_regionBetween (ha.sup hs) (hb.inf hc) MeasurableSet.univ).union
    (measurableSet_regionBetween (hb.sup hc) (ha.inf hs) MeasurableSet.univ)

theorem isolated_mass (ha : Measurable a) (hb : Measurable b)
    (hc : Measurable c) (hs : Measurable s)
    (ia : Integrable a μ) (ib : Integrable b μ)
    (ic : Integrable c μ) (is : Integrable s μ) :
    μ.prod volume (isolated a b c s) = ENNReal.ofReal (lines μ a b c s) := by
  have hd : Disjoint (regionBetween (a ⊔ s) (b ⊓ c) Set.univ)
      (regionBetween (b ⊔ c) (a ⊓ s) Set.univ) := by
    apply Set.disjoint_left.mpr
    rintro ⟨θ,t⟩ ⟨_,h₁,_⟩ ⟨_,_,h₂⟩
    exact (lt_trans h₁ h₂).not_ge ((min_le_left _ _).trans (le_max_left _ _))
  rw [isolated,measure_union hd (measurableSet_regionBetween (hb.sup hc) (ha.inf hs)
    MeasurableSet.univ),mass_region (ha.sup hs) (hb.inf hc) (ia.sup is) (ib.inf ic),
    mass_region (hb.sup hc) (ha.inf hs) (ib.sup ic) (ia.inf is)]
  have h₁ : Integrable (fun θ => max 0 (min (b θ) (c θ) - max (a θ) (s θ))) μ :=
    (integrable_zero Θ ℝ μ).sup ((ib.inf ic).sub (ia.sup is))
  have h₂ : Integrable (fun θ => max 0 (min (a θ) (s θ) - max (b θ) (c θ))) μ :=
    (integrable_zero Θ ℝ μ).sup ((ia.inf is).sub (ib.sup ic))
  unfold lines exposure
  rw [integral_add h₁ h₂,ENNReal.ofReal_add]
  · rfl
  · exact integral_nonneg fun _ => le_max_left _ _
  exact integral_nonneg fun _ => le_max_left _ _

/-- Chosen projections with actual measurability, so all line events
are measurable for the product measure. -/
structure Projection (μ : Measure Θ) where
  val : Θ → ℝ
  measurable : Measurable val
  integrable : Integrable val μ

namespace Projection
variable (A B C : Projection μ)

def affine (u v w : ℝ) : Projection μ where
  val := site A.val B.val C.val u v w
  measurable := ((A.measurable.const_mul u).add (B.measurable.const_mul v)).add
    (C.measurable.const_mul w)
  integrable := integrable_site A.integrable B.integrable C.integrable u v w

def events (S : I → Projection μ) : Events I (Θ × ℝ) (μ.prod volume) where
  hit i := isolated A.val B.val C.val (S i).val
  measurable i := isolated_measurable A.measurable B.measurable C.measurable (S i).measurable
  finite i := by
    rw [isolated_mass A.measurable B.measurable C.measurable (S i).measurable
      A.integrable B.integrable C.integrable (S i).integrable]
    exact ENNReal.ofReal_ne_top

theorem load [Fintype I] [DecidableEq I] (S : I → Projection μ) (i : I) :
    (A.events B C S).grouped.load i = lines μ A.val B.val C.val (S i).val := by
  rw [Events.grouped_load,measureReal_def]
  change (μ.prod volume (isolated A.val B.val C.val (S i).val)).toReal = _
  rw [isolated_mass A.measurable B.measurable C.measurable (S i).measurable
    A.integrable B.integrable C.integrable (S i).integrable,
    ENNReal.toReal_ofReal (lines_nonneg _ _ _ _ _)]

end Projection
end PhasePrices.Triangle
