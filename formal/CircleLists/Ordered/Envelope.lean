import CircleLists.Ordered.JointMasks

/-! Use a common L² envelope, allowing an unbounded base amplitude and a sigma-finite angle measure. -/

noncomputable section
open Finset Matrix
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

open MeasureTheory

namespace Average

variable {Z W C Ω : Type*}
variable [MeasurableSpace Z] [MeasurableSpace W] [MeasurableSpace Ω]
variable {ν : Measure W} {f : Z → W → ℂ} {D : Ω → List (Mask Z W C)} {g : W → ℝ}

theorem integrate_bounded [SFinite ν] (hg : MemLp g 2 ν)
    (u : (Z × Z) × W → ℂ) (hu : Measurable u)
    (h : ∀ z y w, ‖u ((z,y),w)‖ ≤ ‖g w‖^2) :
    Bounded (Matrix.of fun z y => ∫ w, u ((z,y),w) ∂ν) (∫ w, ‖g w‖^2 ∂ν) where
  entries := hu.stronglyMeasurable.integral_prod_right'.measurable
  bound z y := by
    have hg' : Integrable (fun w => ‖g w‖^2) ν := by
      simpa only [sq,Pi.mul_def] using hg.norm.integrable_mul hg.norm
    exact norm_integral_le_of_norm_le hg' (ae_of_all _ (h z y))

variable (μ : Measure Ω) [IsProbabilityMeasure μ]

omit [MeasurableSpace Ω] in
theorem joint_pair {a : Z × W → ℂ} (h : Measurable a) :
    Measurable (fun p : (Z × Z) × W => a (p.1.1,p.2) * conj (a (p.1.2,p.2))) :=
  (h.comp (measurable_fst.fst.prodMk measurable_snd)).mul
    (Complex.continuous_conj.measurable.comp (h.comp (measurable_fst.snd.prodMk measurable_snd)))

theorem column_norm (hf : Majorized ν f g) (z : Z) (w : W) :
    ‖column μ f D w z‖ ≤ ‖g w‖ := by
  rw [column,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (symbol_norm μ D z w)).trans (hf.bound z w)

end Average

end CircleLists.Ordered
