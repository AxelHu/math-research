import CutOverlaps.PacketGainStageRecover
import CutOverlaps.ClockPacketDraw

/-! Extract an arbitrary independent coordinate from a nested
product of finite probability spaces while keeping its exact law. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Components TestGeometry Pressure Pressure.Interval
open CutOverlaps.History.Cylinder
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}


namespace Stage


variable {A X Y V : Type}
    [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A]
    [MeasurableSpace X] [MeasurableSingletonClass X] [Finite X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [Finite Y]
    [MeasurableSpace V] [MeasurableSingletonClass V] [Finite V]
    {γ : Measure A} [IsProbabilityMeasure γ]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {ν : Measure Y} [IsProbabilityMeasure ν] {put : A → X → Y}

def Extract (γ : Measure A) (μ : Measure X) (ν : Measure Y) (put : A → X → Y) : Prop :=
  ∀ F : Y → ℝ, (∫ y, F y ∂ν) = ∫ a, ∫ x, F (put a x) ∂μ ∂γ

theorem Extract.first (γ : Measure A) [IsProbabilityMeasure γ]
    (μ : Measure X) [IsProbabilityMeasure μ] :
    Extract γ μ (γ.prod μ) Prod.mk :=
  fun _ => integral_prod _ Integrable.of_finite

omit [MeasurableSingletonClass A] [Finite A] [IsProbabilityMeasure γ] in
theorem Extract.left (h : Extract γ μ ν put) (τ : Measure V) [IsProbabilityMeasure τ] :
    Extract γ (μ.prod τ) (ν.prod τ) (fun a x => (put a x.1,x.2)) := by
  intro F
  rw [integral_prod _ Integrable.of_finite,h]
  exact integral_congr_ae (ae_of_all _ fun a =>
    (integral_prod (fun x : X × V => F (put a x.1,x.2)) Integrable.of_finite).symm)

omit [MeasurableSingletonClass A] [Finite A] [IsProbabilityMeasure γ] in
theorem Extract.right (h : Extract γ μ ν put) (τ : Measure V) [IsProbabilityMeasure τ] :
    Extract γ (τ.prod μ) (τ.prod ν) (fun a x => (x.1,put a x.2)) := by
  intro F
  rw [integral_prod_symm _ Integrable.of_finite,h]
  exact integral_congr_ae (ae_of_all _ fun a =>
    (integral_prod_symm (fun x : V × X => F (x.1,put a x.2)) Integrable.of_finite).symm)

end Stage
end DistinctPressure.PacketGain
