import CutOverlaps.IidIteration
import CutOverlaps.RealEnclosure

/-! The distribution of the code agrees with every invariant
probability on the original interval. The convergence argument uses
only bounded continuous tests. -/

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

include sys in
theorem converge (x : segment) (w : Path A) :
    Tendsto (fun n => composeMaps f n w x) atTop (𝓝 (point f w)) := by
  have inter : (interior segment).Nonempty := by
    rw [segment,interior_Icc]
    exact nonempty_Ioo.mpr zero_lt_one
  obtain ⟨r,_,_⟩ := Lift.real_enclosure (I := segment) isCompact_Icc (convex_Icc 0 1)
    inter sys.forward sys.analytic sys.slope isOpen_univ (subset_univ _)
  rw [point_eq r]
  exact prefix_limit r x x.property w

theorem identify (fixed : Invariant ν sys μ) (meas : Measurable (point f)) :
    μ.map (Subtype.val : segment → ℝ) = (independent ν).map (point f) := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro h
  rw [integral_map_of_stronglyMeasurable measurable_subtype_coe h.continuous.stronglyMeasurable,
    integral_map_of_stronglyMeasurable meas h.continuous.stronglyMeasurable]
  let g : segment → ℝ := fun x => h x
  have hg : Continuous g := h.continuous.comp continuous_subtype_val
  let test (n : ℕ) (v : Word A n) := ∫ x, g (walk sys v x) ∂μ
  let F (n : ℕ) (w : Path A) := test n (block 0 n w)
  have flat (n : ℕ) : (∫ w, F n w ∂independent ν) = ∫ x, g x ∂μ :=
    (average ν n (test n)).trans (iterate ν sys μ fixed g hg n)
  have stop (w : Path A) : Tendsto (fun n => F n w) atTop (𝓝 (h (point f w))) := by
    have c : (∫ _ : segment, h (point f w) ∂μ) = h (point f w) := by simp
    rw [← c]
    refine tendsto_integral_of_dominated_convergence (F := fun n x => g (walk sys (block 0 n w) x))
      (fun _ => ‖h‖) (fun n => (hg.comp (continuous_walk sys _)).aestronglyMeasurable)
      (integrable_const _) (fun n => Eventually.of_forall fun _ => h.norm_coe_le_norm _) ?_
    refine Eventually.of_forall fun x => ?_
    change Tendsto (fun n => h (product f (block 0 n w) x)) atTop _
    simp only [read_product]
    exact (h.continuous.tendsto _).comp (converge sys x w)
  have lim : Tendsto (fun n => ∫ w, F n w ∂independent ν) atTop
      (𝓝 (∫ w, h (point f w) ∂independent ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖h‖) (fun n =>
      ((measurable_of_finite (test n)).comp (measurable_block _ _)).aestronglyMeasurable)
      (integrable_const _) (fun n => Eventually.of_forall fun w => ?_) (Eventually.of_forall stop)
    have e : ‖∫ x, g (walk sys (block 0 n w) x) ∂μ‖ ≤ ‖h‖ * μ.real univ :=
      norm_integral_le_of_norm_le_const (Eventually.of_forall fun _ => h.norm_coe_le_norm _)
    simpa only [probReal_univ,mul_one] using e
  simp only [flat] at lim
  exact tendsto_nhds_unique tendsto_const_nhds lim

end CutOverlaps.Line.Iid
