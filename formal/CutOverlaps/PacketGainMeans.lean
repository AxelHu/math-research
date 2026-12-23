import CutOverlaps.PacketGainSource
import CutOverlaps.EventDrift

/-! The two distinct losses used in the construction. Target loss
is averaged over distinct maps. Reused loss is additive along a
stationary path, with no distortion cost per old record. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain

theorem pulled_mean {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {μ : Measure Ω} {ν : Measure X} {π : Ω → X} (mp : MeasurePreserving π μ ν)
    {g : X → ℝ} (it : Integrable g ν) :
    (∫ z, g (π z) ∂μ) = ∫ x, g x ∂ν := by
  rw [← mp.map_eq] at it ⊢
  exact (integral_map mp.measurable.aemeasurable it.aestronglyMeasurable).symm

theorem drift_mean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω → Ω} {g : Ω → ℝ} (h : MeasurePreserving T μ μ) (it : Integrable g μ) (m : ℕ) :
    (∫ z, Drift.total T g m z ∂μ) = m * ∫ x, g x ∂μ := by
  induction m with
  | zero => simp [Drift.total]
  | succ m ih =>
    have prev := Drift.total_integrable h it m
    have ip : Integrable (fun x => Drift.total T g m (T x)) μ := h.integrable_comp_of_integrable prev
    simp only [Drift.step]
    rw [integral_add ip it,pulled_mean h prev,ih,Nat.cast_succ,add_mul,one_mul]

variable {K : Set unitInterval} (q : Source K) {α : Type*} [Monoid α]
    {S : Pressure.System α} {n : ℕ} {p : α → ℝ} (u : q.A → Scale.Support S n)

theorem target_mean (law : ∀ x, q.ν.real (u ⁻¹' {x}) = Scale.law S n p x) :
    (∫ a, Pressure.loss S.scale (u a).val ∂q.ν) =
      Pressure.meanLoss (S.maps n) p S.scale := by
  letI : MeasurableSpace (Scale.Support S n) := ⊤
  letI : MeasurableSingletonClass (Scale.Support S n) := ⟨fun _ => trivial⟩
  have mu : Measurable u := measurable_of_finite _
  have mp : MeasurePreserving u q.ν (q.ν.map u) := ⟨mu,rfl⟩
  let l (x : Scale.Support S n) := Pressure.loss S.scale x.val
  have it : Integrable l (q.ν.map u) := Integrable.of_finite
  have h := pulled_mean mp it
  rw [integral_fintype it] at h
  rw [Pressure.meanLoss,← Finset.sum_attach (S.maps n)]
  refine h.trans (Finset.sum_congr rfl fun x _ => ?_)
  rw [smul_eq_mul,measureReal_def,Measure.map_apply mu (measurableSet_singleton _)]
  exact congrArg (· * l x) (law x)

end DistinctPressure.PacketGain
