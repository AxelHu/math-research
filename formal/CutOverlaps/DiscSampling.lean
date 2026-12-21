import CutOverlaps.RegularDiscs
import CutOverlaps.ObservedPrefix

/-! Uniform control of the mass lost on the actual H block in
the original law and in the geometric experiment. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Avoid
open Grid Components

universe v
variable {A ι X Y : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [Nonempty A] [MetricSpace X] [MetricSpace Y] {f : A → Action X}
    {p : Process A} {c : ι → ℕ → ℤ} {R : ι → Set (Path A)}
    {j : ι} {k m : ℕ}

omit [Nonempty A] in
theorem selected_word (cuts : FirstCut (c j) m (k+1))
    (mass : 0 < (p.reference (c j) (k+1)).real (R j))
    (hR : MeasurableSet (R j)) (tail : later m (R j))
    (b : ℕ) (W : Set (Word A m)) :
    (experiment p b (selected p c (k+1) R j)).real (block b m ⁻¹' W)ᶜ =
      p.law.real (block 0 m ⁻¹' W)ᶜ := by
  have nz : p.reference (c j) (k+1) (R j) ≠ 0 := by
    intro zero
    exact mass.ne' ((measureReal_eq_zero_iff (measure_ne_top _ _)).mpr zero)
  haveI : IsProbabilityMeasure (selected p c (k+1) R j) := by
    letI := ProbabilityTheory.cond_isProbabilityMeasure nz
    exact Measure.isProbabilityMeasure_map measurable_future.aemeasurable
  have meas : MeasurableSet Wᶜ := (Set.toFinite Wᶜ).measurableSet
  rw [←preimage_compl,←preimage_compl,measureReal_def,experiment_initial p _ b meas]
  exact selected_initial p cuts mass hR tail meas

variable {C L N : ℕ} {d η : ℝ} {J : Type v} [Fintype J] {incl : X → Y}

theorem Scale.selected (h : Scale.{v} p f d η C L)
    (cuts : FirstCut (c j) m (k+1)) (mass : 0 < (p.reference (c j) (k+1)).real (R j))
    (hR : MeasurableSet (R j)) (tail : later m (R j))
    (b : ℕ) (hn : 0 < N) (size : (Fintype.card J:ℝ) ≤ d^N)
    (iso : Isometry incl) (centers : J → Y) (long : L*N ≤ m) :
    (experiment p b (selected p c (k+1) R j)).real
      (block b m ⁻¹' safe f incl m (tolerance ((C*N:ℕ):ℝ)) centers)ᶜ ≤ η := by
  rw [selected_word cuts mass hR tail]
  exact h.discs hn size iso centers long

end CutOverlaps.Avoid
