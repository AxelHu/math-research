import CircleLists.Ordered.KernelOrder

/-! Measurability of the input data before any translation or angle averaging. -/

noncomputable section
open Finset Matrix
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

open MeasureTheory

namespace Average

variable {Z W C Ω : Type*}
variable [MeasurableSpace Z] [MeasurableSpace W] [MeasurableSpace Ω]
variable {ν : Measure W} {f : Z → W → ℂ} {D : Ω → List (Mask Z W C)} {g : W → ℝ}

structure Joint (D : Ω → List (Mask Z W C)) : Prop where
  nestedLists : ∀ ω, nested (D ω)
  factors : Measurable (fun p : (Z × W) × Ω => full (D p.2) p.1.1 p.1.2)
  pairs : Measurable (fun p : ((Z × Z) × W) × Ω =>
    surviving (D p.2) p.1.1.1 p.1.1.2 p.1.2)

structure Majorized (ν : Measure W) (f : Z → W → ℂ) (g : W → ℝ) : Prop where
  joint : Measurable (fun p : Z × W => f p.1 p.2)
  envelope : MemLp g 2 ν
  bound : ∀ z w, ‖f z w‖ ≤ ‖g w‖

theorem Majorized.rows (hf : Majorized ν f g) (z : Z) : MemLp (f z) 2 ν := by
  have hm : Measurable (f z) := hf.joint.comp (measurable_const.prodMk measurable_id)
  exact hf.envelope.mono hm.aestronglyMeasurable (ae_of_all _ (hf.bound z))

theorem attach_pin (z : Z) :
    Measurable (fun p : W × Ω => ((z,p.1),p.2)) :=
  (measurable_const.prodMk measurable_fst).prodMk measurable_snd

theorem Joint.admissible (h : Joint D) : Admissible D where
  nestedLists := h.nestedLists
  factors z := h.factors.comp (attach_pin z)
  pairs z y := h.pairs.comp (attach_pin (z,y))

variable (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem Joint.symbol (h : Joint D) :
    Measurable (fun p : Z × W => Average.symbol μ D p.1 p.2) :=
  h.factors.stronglyMeasurable.integral_prod_right'.measurable

theorem Joint.pairSymbol (h : Joint D) :
    Measurable (fun p : (Z × Z) × W => Average.pairSymbol μ D p.1.1 p.1.2 p.2) :=
  h.pairs.stronglyMeasurable.integral_prod_right'.measurable

theorem Joint.column (h : Joint D) (hf : Majorized ν f g) :
    Measurable (fun p : Z × W => Average.column μ f D p.2 p.1) :=
  hf.joint.mul (h.symbol μ)

end Average

end CircleLists.Ordered
