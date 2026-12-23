import CutOverlaps.PacketGainBernoulli
import DistinctPressure.PacketRate

/-! The information inequality for independent packet records follows
from exact dimensionality of the projected measure. Neither a lower
bound on the semigroup entropy nor the exact overlap formula is used. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Line Components

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [Nonempty A] {f : A → ℝ → ℝ} {K : Set unitInterval}
    (ν : Measure A) [IsProbabilityMeasure ν] (r : Realized f Line.segment Unit)

def ambient (K : Set unitInterval) := (Subtype.val : unitInterval → ℝ) '' K

omit [MeasurableSingletonClass A] in
theorem point_mem (compact : IsCompact K) (live : K.Nonempty)
    (forward : ∀ a, MapsTo (f a) (ambient K) (ambient K)) (w : Path A) :
    (r.observation.point w : ℝ) ∈ ambient K := by
  obtain ⟨x,hx⟩ := live
  have all (n : ℕ) : MapsTo (composeMaps f n w) (ambient K) (ambient K) := by
    induction n with
    | zero => exact mapsTo_id _
    | succ n ih => exact ih.comp (forward (w n))
  apply (compact.image continuous_subtype_val).isClosed.mem_of_tendsto
    (prefix_limit r x x.property w)
  exact Filter.Eventually.of_forall (fun n => all n (mem_image_of_mem _ hx))

theorem supported (compact : IsCompact K) (live : K.Nonempty)
    (forward : ∀ a, MapsTo (f a) (ambient K) (ambient K)) :
    r.observation.imageLaw (bernoulli ν) (ambient K) = 1 := by
  have pre : (Subtype.val ∘ r.observation.point) ⁻¹' ambient K = univ :=
    eq_univ_of_forall (point_mem r compact live forward)
  rw [Phase.Presentation.imageLaw, Measure.map_apply
    (measurable_subtype_coe.comp r.observation.on_core)
    (show MeasurableSet (ambient K) from (compact.image continuous_subtype_val).measurableSet), pre, measure_univ]

omit [MeasurableSingletonClass A] in
theorem exponent_eq :
    exponent f (bernoulli ν) = r.observation.lyapunov (bernoulli ν) := by
  unfold exponent Phase.Presentation.lyapunov Phase.Presentation.speed
  simp only [point_eq r, Function.comp_apply, Real.norm_eq_abs]

theorem information_bound (sys : Interval f) (compact : IsCompact K) (live : K.Nonempty)
    (forward : ∀ a, MapsTo (f a) (ambient K) (ambient K)) :
    0 < exponent f (bernoulli ν) ∧
      (seen r).pointInfo (bernoulli ν) 1 ≤ (dimH K).toReal * exponent f (bernoulli ν) := by
  have small (a) (x) (hx : x ∈ Line.segment) : ‖deriv (f a) x‖ < 1 :=
    (Real.norm_eq_abs _).trans_lt (sys.slope a x hx).2
  obtain ⟨d⟩ := Distortion.analytic r.system isCompact_Icc
    (r.contains.trans r.system.sub) sys.forward sys.analytic small
  have ne : Line.segment.Nonempty := ⟨0,origin⟩
  have pos := r.observation.lyapunov_positive d ne r.contains (bernoulli ν)
  have dim := r.observation.image_hausdorff d ne r.contains (bernoulli ν)
  have b := dim.positive (ambient K) (by rw [supported ν r compact live forward]; exact one_ne_zero)
  rw [ambient, isometry_subtype_coe.dimH_image] at b
  have finite : dimH K ≠ ⊤ :=
    ne_of_lt ((Defect.interval_dim_le_one K).trans_lt ENNReal.one_lt_top)
  rw [exponent_eq ν r, first_info]
  exact ⟨pos,(div_le_iff₀ pos).mp ((ENNReal.ofReal_le_iff_le_toReal finite).mp b)⟩

end DistinctPressure.PacketGain
