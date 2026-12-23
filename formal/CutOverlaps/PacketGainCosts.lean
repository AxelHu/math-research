import CutOverlaps.PacketGainPaths

/-! Convert derivative comparisons on single records into the exact
mean loss used by the pressure argument. Reuse costs m times the
stationary loss, with all marker overhead outside that product. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain.Source
open Line Angles TestGeometry

variable {K : Set unitInterval} (q o : Source K) {m : ℕ}

def loss (g : ℝ → ℝ) (x : ℝ) := CutOverlaps.bits ‖deriv g x‖

variable {α : Type*} [Monoid α] {S : Pressure.System α} {n : ℕ}
    {p : α → ℝ} (u : q.A → Scale.Support S n) {extra : ℝ}

theorem first_cost (law : ∀ x, q.ν.real (u ⁻¹' {x}) = Scale.law S n p x)
    (bound : ∀ a, ∀ x ∈ Line.segment,
      loss (q.f a) x ≤ Pressure.loss S.scale (u a).val + extra) :
    q.data.lyapunov ≤ Pressure.meanLoss (S.maps n) p S.scale + extra := by
  let l (a : q.A) := Pressure.loss S.scale (u a).val
  have it : Integrable l q.ν := Integrable.of_finite
  have ic : Integrable (fun w : Path q.A => l (w 0)) q.paths :=
    q.head_map.integrable_comp_of_integrable it
  have h : ∀ w, q.model.observation.speed w ≤ l (w 0) + extra :=
    fun w => bound _ _ (q.model.coded (shift 1 w))
  have le := integral_mono q.speed_integrable (ic.add (integrable_const extra)) h
  simp only [Pi.add_apply] at le
  rw [integral_add ic (integrable_const _),pulled_mean q.head_map it,
    integral_const,probReal_univ,one_smul,q.speed_mean] at le
  rw [← target_mean q u law]
  exact le

theorem reused_cost (law : ∀ x, q.ν.real (u ⁻¹' {x}) = Scale.law S n p x)
    (π : q.A → Word o.A m)
    (old : MeasurePreserving π q.ν (marginal (bernoulli o.ν) m))
    (bound : ∀ a, ∀ x ∈ Line.segment, ∀ y ∈ Line.segment,
      loss (q.f a) x ≤ Pressure.loss S.scale (u a).val +
        loss (product o.f (π a)) y + extra) :
    q.data.lyapunov ≤ Pressure.meanLoss (S.maps n) p S.scale + m * o.data.lyapunov
      + extra := by
  let l (a : q.A) := Pressure.loss S.scale (u a).val
  have it : Integrable l q.ν := Integrable.of_finite
  have fresh := q.new_paths o
  have prior := q.old_paths o old
  have record : MeasurePreserving (fun z : q.jointPaths o => z.2.1 0) (q.joining o) q.ν :=
    q.head_map.comp fresh
  have ip : Integrable (fun z : q.jointPaths o => l (z.2.1 0)) (q.joining o) :=
    record.integrable_comp_of_integrable it
  have iq : Integrable (fun z : q.jointPaths o => q.model.observation.speed z.2.1)
      (q.joining o) := fresh.integrable_comp_of_integrable q.speed_integrable
  have stationary := shift_preserving (bernoulli o.ν) 1
  have drift := Drift.total_integrable stationary o.speed_integrable m
  have io : Integrable (fun z => Drift.total (shift 1) o.model.observation.speed m
      (q.continueOld o π z)) (q.joining o) := prior.integrable_comp_of_integrable drift
  have h (z : q.jointPaths o) : q.model.observation.speed z.2.1 ≤ l (z.2.1 0) +
      Drift.total (shift 1) o.model.observation.speed m (q.continueOld o π z) + extra := by
    rw [q.exact_old o π z]
    exact bound _ _ (q.model.coded _) _ (o.model.coded _)
  have sum : Integrable (fun z : q.jointPaths o => l (z.2.1 0) +
      Drift.total (shift 1) o.model.observation.speed m (q.continueOld o π z))
      (q.joining o) := ip.add io
  have le := integral_mono iq (sum.add (integrable_const extra)) h
  simp only [Pi.add_apply] at le
  rw [integral_add sum (integrable_const _),integral_add ip io,
    integral_const,probReal_univ,one_smul,pulled_mean fresh q.speed_integrable,
    pulled_mean record it,pulled_mean prior drift] at le
  have e : (∫ z, Drift.total (shift 1) o.model.observation.speed m z ∂o.paths) =
      m * o.data.lyapunov := (drift_mean stationary o.speed_integrable m).trans
    (congrArg ((m:ℝ) * ·) o.speed_mean)
  rw [← target_mean q u law, ← q.speed_mean, ← e]
  exact le

end DistinctPressure.PacketGain.Source
