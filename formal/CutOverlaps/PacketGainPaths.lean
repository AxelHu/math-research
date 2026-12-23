import CutOverlaps.PacketGainMeans
import CutOverlaps.PacketGainCoupling

/-! A joining in which the inserted old records are literally the
initial segment of the stationary old process. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain.Source
open Line Angles TestGeometry

variable {K : Set unitInterval} (q o : Source K) {m : ℕ}

theorem head_map : MeasurePreserving (fun w : Path q.A => w 0) q.paths q.ν :=
  ⟨measurable_pi_apply _,Measure.infinitePi_map_eval (fun _ : ℤ => q.ν) 0⟩

theorem speed_integrable : Integrable q.model.observation.speed q.paths := by
  obtain ⟨d⟩ := distortion q.model q.sys
  exact q.model.observation.integrable_speed d ⟨0,origin⟩ q.model.contains (bernoulli q.ν)

theorem speed_mean :
    (∫ w, q.model.observation.speed w ∂q.paths) = q.data.lyapunov :=
  (exponent_eq q.ν q.model).symm

abbrev jointPaths := Path o.A × Path q.A × Path o.A

def joining := o.paths.prod (q.paths.prod o.paths)

instance prob_joining : IsProbabilityMeasure (q.joining o) := by
  unfold joining
  infer_instance

def continueOld (π : q.A → Word o.A m) (z : q.jointPaths o) :=
  insertWord (z.1, π (z.2.1 0), z.2.2)

theorem old_records (π : q.A → Word o.A m) (z : q.jointPaths o) :
    block 0 m (q.continueOld o π z) = π (z.2.1 0) := insert_at _

theorem new_paths :
    MeasurePreserving (fun z : q.jointPaths o => z.2.1) (q.joining o) q.paths := by
  have a : MeasurePreserving Prod.snd (q.joining o) (q.paths.prod o.paths) :=
    ⟨measurable_snd,Measure.snd_prod⟩
  have b : MeasurePreserving Prod.fst (q.paths.prod o.paths) q.paths :=
    ⟨measurable_fst,Measure.fst_prod⟩
  exact b.comp a

theorem old_paths {π : q.A → Word o.A m}
    (law : MeasurePreserving π q.ν (marginal (bernoulli o.ν) m)) :
    MeasurePreserving (q.continueOld o π) (q.joining o) o.paths :=
  (insert_preserving o.ν m).comp ((MeasurePreserving.id o.paths).prod
    ((law.comp q.head_map).prod (MeasurePreserving.id o.paths)))

theorem exact_old (π : q.A → Word o.A m) (z : q.jointPaths o) :
    Drift.total (shift 1) o.model.observation.speed m (q.continueOld o π z) =
      CutOverlaps.bits ‖deriv (product o.f (π (z.2.1 0)))
        (o.model.observation.point (shift m (q.continueOld o π z)))‖ := by
  obtain ⟨d⟩ := distortion o.model o.sys
  rw [o.model.observation.exact_sum d ⟨0,origin⟩ o.model.contains,
    ← old_records q o π z,read_product]

end DistinctPressure.PacketGain.Source
