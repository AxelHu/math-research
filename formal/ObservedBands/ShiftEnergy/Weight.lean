import ObservedBands.Visible.Bulk
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Unit weights are stable under modulation and multiplication by
normalized coordinates. This is the only closure property needed
from the family of measures in the energy argument. -/

noncomputable section
namespace ShiftEnergy
open MeasureTheory Real Filter Topology Set Visible PeakFlat.LowPassSchwartz
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ν : Measure V}
  {f : V → ℂ} {Q : ℝ}

structure Good (ν : Measure V) (f : V → ℂ) : Prop where
  measurable : AEStronglyMeasurable f ν
  bounded : ∀ᵐ x ∂ν, ‖f x‖≤1

def moment (Q : ℝ) (v : V) (f : V → ℂ) (x : V) :=
  f x*(↑(⟪x,v⟫/Q):ℂ)

omit [BorelSpace V] [InnerProductSpace ℝ V] [NormedAddCommGroup V] in
theorem constant_good (ν : Measure V) : Good ν (fun _ => 1) :=
  ⟨aestronglyMeasurable_const,Eventually.of_forall fun _ => (norm_one (α:=ℂ)).le⟩

theorem Good.modulate (h : Good ν f) (y : V) :
    Good ν (fun x => f x*phase y x) := by
  refine ⟨h.measurable.mul (phase_measurable _).aestronglyMeasurable,?_⟩
  filter_upwards [h.bounded] with x hx
  rwa [norm_mul,phase_norm,mul_one]

theorem Good.normalized (h : Good ν f) (hq : 0<Q) (hs : ∀ᵐ x ∂ν, ‖x‖≤Q)
    {v : V} (hv : ‖v‖=1) : Good ν (moment Q v f) := by
  have hc : Continuous (fun x : V => (↑(⟪x,v⟫/Q):ℂ)) := by fun_prop
  refine ⟨h.measurable.mul hc.aestronglyMeasurable,?_⟩
  filter_upwards [h.bounded,hs] with x hx hb
  rw [moment,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos hq]
  have hu : |⟪x,v⟫|≤Q := (abs_real_inner_le_norm x v).trans (by rwa [hv,mul_one])
  exact mul_le_one₀ hx (by positivity) ((div_le_one hq).mpr hu)

omit [MeasurableSpace V] [BorelSpace V] in
theorem twist_identity (f : V → ℂ) (y ξ x : V) :
    f x*phase (ξ+y) x=f x*phase y x*phase ξ x := by
  rw [phase_add]
  ring

omit [BorelSpace V] in
theorem transform_shift (ν : Measure V) (f : V → ℂ) (y ξ : V) :
    transform ν f (ξ+y)=transform ν (fun x => f x*phase y x) ξ := by
  unfold transform
  simp_rw [twist_identity f y ξ]

variable [IsFiniteMeasure ν]

omit [BorelSpace V] [InnerProductSpace ℝ V] [NormedAddCommGroup V] in
theorem Good.integrable (h : Good ν f) : Integrable f ν :=
  ⟨h.measurable,HasFiniteIntegral.of_bounded h.bounded⟩

omit [BorelSpace V] in
theorem Good.uniform (h : Good ν f) (ξ : V) :
    ‖transform ν f ξ‖ ≤ ν.real Set.univ := by
  have he : ∀ᵐ x ∂ν, ‖f x*phase ξ x‖≤1 := by
    filter_upwards [h.bounded] with x hx
    rwa [norm_mul,phase_norm,mul_one]
  simpa only [transform,one_mul] using norm_integral_le_of_norm_le_const he

theorem Good.continuous (h : Good ν f) : Continuous (transform ν f) := by
  apply continuous_iff_continuousAt.mpr
  intro ξ
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
    (Eventually.of_forall fun y => (h.modulate y).measurable)
    (Eventually.of_forall fun y => (h.modulate y).bounded) (integrable_const _) ?_
  exact Eventually.of_forall fun x =>
    (show Continuous (fun y : V => f x*phase y x) by unfold phase; fun_prop).tendsto ξ

end ShiftEnergy
