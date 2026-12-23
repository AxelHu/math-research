import CutOverlaps.ClockPacketEarly

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

open scoped Classical

theorem counting {X Y I : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y] [Finite X] [Finite Y] [Fintype I]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A : Set X) (T : Set Y) (f : I → X → Y)
    (push : ∀ i, MeasurePreserving (f i) μ ν) {c : ℝ}
    (hit : ∀ x ∈ A, c ≤ (Finset.univ.filter fun i => f i x ∈ T).card) :
    μ.real A * c ≤ Fintype.card I * ν.real T := by
  let F := fun (i : I) (x : X) => T.indicator (fun _ => (1:ℝ)) (f i x)
  have e (i : I) : (∫ x, F i x ∂μ) = ν.real T := by
    unfold F
    rw [← integral_map (push i).measurable.aemeasurable
      (measurable_of_countable _).aestronglyMeasurable, (push i).map_eq,
      integral_indicator (Set.to_countable _).measurableSet,setIntegral_const,smul_eq_mul,mul_one]
  have k : (∫ x, A.indicator (fun _ => c) x ∂μ) ≤
      ∫ x, ∑ i : I, F i x ∂μ := by
    refine integral_mono Integrable.of_finite Integrable.of_finite ?_
    intro x
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx]
      simpa only [F,Set.indicator,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
        using hit x hx
    rw [Set.indicator_of_notMem hx]
    exact Finset.sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  rw [integral_indicator (Set.to_countable _).measurableSet,setIntegral_const,smul_eq_mul,
    integral_finset_sum _ (fun _ _ => Integrable.of_finite)] at k
  simpa only [e,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using k

open Pressure.Interval

variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {K : Set unitInterval} {q : Source K} {r : Original G q}
    {f g : σ} {s h m : ℕ} (p : Draw r f g s h)

namespace Draw

def run (t : Fin (h+1)) (w : Word p.Wheel m) : Word q.A m :=
  fun j => p.read (p.roll t (w j))

theorem run_preserving (t : Fin (h+1)) (m : ℕ) :
    MeasurePreserving (p.run (m := m) t) (p.joint m) (row q m) :=
  (p.joint_preserving m).comp (repeat_map (p.roll_preserving t) m)

theorem pay (i : Fin (s+1)) (T : Set (Word q.A m)) {c : ℝ} (pc : 0 ≤ c)
    (hit : ∀ w ∈ p.ready m i, c*(h+1) ≤
      (Finset.univ.filter fun t => p.run t w ∈ T).card) :
    ((1/2:ℝ)^(i.val+2))^m * c ≤ (row q m).real T := by
  have k := counting (p.joint m) (row q m) (p.ready m i) T p.run
    (fun t => p.run_preserving t m) hit
  rw [Fintype.card_fin,Nat.cast_add,Nat.cast_one] at k
  apply (mul_le_mul_of_nonneg_right (p.ready_mass i m) pc).trans
  apply le_of_mul_le_mul_right _ (show 0 < (h:ℝ)+1 by positivity)
  linarith only [k]

end Draw

end DistinctPressure.PacketGain.Clock
