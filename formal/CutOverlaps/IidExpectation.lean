import CutOverlaps.IidPair

/-! The Lyapunov exponent in terms of the one-letter weights and
the original invariant probability. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
open scoped Classical
namespace CutOverlaps.Line.Iid
open Components TestGeometry

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    (ν : Measure A) [IsProbabilityMeasure ν] {n : ℕ}

variable [Nonempty A] {f : A → ℝ → ℝ} (sys : Interval f)
    (μ : Measure segment) [IsProbabilityMeasure μ]

theorem mean (meas : Measurable (point f))
    (g : A → segment → ℝ) (cont : ∀ i, Continuous (g i)) :
    (∫ w, g (w 0) (code sys (shift 1 w)) ∂independent ν) =
      ∑ i, ν.real {i} * ∫ x, g i x ∂(independent ν).map (code sys) := by
  let law := (independent ν).map (code sys)
  let h : A × segment → ℝ := fun z => g z.1 z.2
  have mh : Measurable h :=
    measurable_from_prod_countable_right fun i => (cont i).measurable
  have hi : Integrable h (ν.prod law) := by
    refine (integrable_prod_iff mh.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall fun i => ?_,Integrable.of_finite⟩
    exact (cont i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have m : Measurable (fun w : Path A => (w 0, code sys (shift 1 w))) :=
    (measurable_pi_apply _).prodMk ((measurable_code sys meas).comp (measurable_shift 1))
  change (∫ w, h (w 0, code sys (shift 1 w)) ∂independent ν) = _
  rw [← integral_map_of_stronglyMeasurable m mh.stronglyMeasurable,pair ν sys meas,
    integral_prod h hi,integral_fintype Integrable.of_finite]
  rfl

def chi (f : A → ℝ → ℝ) (μ : Measure segment) :=
  ∑ i, ν.real {i} * ∫ x, bits |deriv (f i) x| ∂μ

theorem exponent_eq (fixed : Invariant ν sys μ) (meas : Measurable (point f)) :
    exponent f (bernoulli ν) = chi ν f μ := by
  let g (i : A) (x : segment) := bits |deriv (f i) x|
  have cont (i : A) : Continuous (g i) := by
    have h : Continuous (fun x : segment => |deriv (f i) x|) :=
      (sys.analytic i).deriv.continuousOn.abs.comp_continuous
        continuous_subtype_val (fun x => x.property)
    exact (h.log (fun x => (sys.slope i x x.property).1.ne')).neg.div_const _
  have he := mean ν sys meas g cont
  rw [law_code ν sys μ fixed meas] at he
  exact he

end CutOverlaps.Line.Iid
