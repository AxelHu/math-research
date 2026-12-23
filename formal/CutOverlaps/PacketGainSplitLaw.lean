import CutOverlaps.PacketGainSplitLabels
import CutOverlaps.HistoryGuardSizes

/-! The requested uniform guarding law. All slot choices are
sampled according to the single law selected before n, and
the activation criteria are uniform for every x ≥ n. -/

noncomputable section
open Set Metric Filter Topology CutOverlaps MobiusOverlaps.Cuts
open CutOverlaps.Components CutOverlaps.Phase
open HolomorphicOverlaps AnalyticOverlaps.Field
open scoped Classical Pointwise
namespace DistinctPressure.PacketGain.Guarding
open Pressure Pressure.Interval

variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {φ : σ → ℂ → ℂ} {n : ℕ}

open CollisionSum
namespace Atlas.Reserve
variable {r : Atlas G} (z : r.Reserve) {K : Set unitInterval}

set_option maxHeartbeats 1400000 in
theorem guards (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval) (h : Invariant G K) :
    z.S.Guards analytic h z.factor := by
  intro R ζ hz
  let P := (G.family.system.letters.card:ℝ)
  have pos : 1 ≤ P := by
    unfold P
    exact_mod_cast (show 1 ≤ G.family.system.letters.card from G.family.system.nonempty.card_pos)
  have bound := CutOverlaps.History.Trial.guard_sizes P ζ pos hz R z.fees.C z.fees.D z.fees.J z.M
  filter_upwards [bound] with n sizes
  intro m o w s g law hn hm t _ short
  letI := targetMetric G analytic s.d n
  intro x hx k a b eq e
  obtain ⟨u,hu,room,sep,paid⟩ := sizes x hx
  let Y := s.fixedRow g t e
  let put := fun c : Fin k → Scale.Support G.family.system n => fun i => s.tested (c i)
  let report := fun v : Row (Word z.S.A (m*o.slots)) k =>
    s.reportRow g analytic h law hn hm ((2+ζ)*x) (fun i => s.fill (m := m) g t (e i,v i))
  refine Y.witness z (put b) (put a) (m := R*n*k) a b (Scale.part (P^n) (2*x)) report
    (ε := tolerance (Scale.resolution x)) (tolerance_pos _).le hu
    (fun v => s.cap g analytic h law hn hm t e b v short)
    (fun v => s.cap g analytic h law hn hm t e a v short)
    (fun _ => rfl) ?_ room ?_ ?_
  · exact fun i => s.tested_close analytic (eq i)
  · exact fun _ ne => s.tested_apart analytic sep ne
  intro v same p
  have c := s.report_close g analytic h law hn hm ((2+ζ)*x)
    (fun i => s.fill (m := m) g t (e i,v i)) b a same p
  rw [←s.product_eq g analytic h law hn hm t e b v,
    ←s.product_eq g analytic h law hn hm t e a v] at c
  exact c.trans paid

end Atlas.Reserve

end DistinctPressure.PacketGain.Guarding
