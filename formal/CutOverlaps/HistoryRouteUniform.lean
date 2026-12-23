import CutOverlaps.HistoryRoutePrice

/-! A uniform marker is tested only against the actual record
whose label has to be recovered and the known suffix. -/

noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CutOverlaps.History.Route
open Cells

variable {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {B : Set Ω} {Y P : Cells Ω}
variable {E J : Type*} {s : ℕ}
variable [Fintype Ω] [MeasurableSingletonClass Ω]

def Uniform (μ : Measure Ω) (i : Ω → Fin s) (r : Ω → X) : Prop :=
  ∀ f : X → Fin s → ℝ,
    (s:ℝ) * (∫ w, f (r w) (i w) ∂μ) = ∫ w, ∑ j, f (r w) j ∂μ

theorem pool [Fintype X] (μ : Measure Ω) [IsFiniteMeasure μ] (r : Ω → X) (f : X → ℝ) :
    (∫ w, f (r w) ∂μ) = ∑ x, μ.real {w | r w = x} * f x := by
  have maps (w : Ω) (_ : w ∈ Finset.univ) : r w ∈ Finset.univ := Finset.mem_univ _
  rw [integral_fintype Integrable.of_finite,←Finset.sum_fiberwise_of_maps_to maps]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [←integral_indicator_one (Set.to_countable _).measurableSet,
    integral_fintype Integrable.of_finite,Finset.sum_mul,Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [smul_eq_mul,Set.indicator,mem_setOf_eq,Pi.one_apply,mul_ite,mul_one,mul_zero]
  split <;> simp_all

theorem uniform [Fintype X] {i : Ω → Fin s} {r : Ω → X}
    (h : ∀ x j, (s:ℝ) * μ.real {w | (r w,i w) = (x,j)} = μ.real {w | r w = x}) :
    Uniform μ i r := by
  intro f
  rw [pool μ (fun w => (r w,i w)) (fun t => f t.1 t.2),pool μ r (fun x => ∑ j, f x j),
    Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [←mul_assoc,h]

omit [IsFiniteMeasure μ] [Fintype Ω] [MeasurableSingletonClass Ω] in
theorem Uniform.map {i : Ω → Fin s} {r : Ω → X} (h : Uniform μ i r) (f : X → E) :
    Uniform μ i (f ∘ r) := fun g => h (fun x => g (f x))

end CutOverlaps.History.Route
