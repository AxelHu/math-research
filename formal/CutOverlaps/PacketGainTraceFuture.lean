import CutOverlaps.PacketGainTraceSolve

/-! A specified future makes the output state nearly determined.
Only its original length matters, so all fixed steps are allowed. -/

noncomputable section
open Set Metric Filter Topology CutOverlaps MobiusOverlaps.Cuts
open CutOverlaps.Components CutOverlaps.Phase
open HolomorphicOverlaps AnalyticOverlaps.Field
open scoped Classical Pointwise
namespace DistinctPressure.PacketGain.Guarding
open Pressure Pressure.Interval

variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {φ : σ → ℂ → ℂ} {n : ℕ}

namespace Atlas
variable {r : Atlas G}
namespace Fees
variable {δ : ℝ} {a b p : Piece G} {m k : ℕ}
    (t : r.Fees δ)

def terminal (m k : ℕ) := t.D*m+(t.amplify m k+1)

variable {t} {P Q : ℂ → ℂ} {a' b' q : Piece G}

theorem Solves.near_suffix (s : t.Solves a b P) (short : b.length ≤ m)
    (close : ∀ x : unitInterval, dist (a.act (p.act x)) (b.act (q.act x)) ≤
      period (t.terminal m k)) (x : unitInterval) :
    dist (P (p.act x : ℝ)) (q.act x : ℝ) ≤ period (t.amplify m k + 1) := by
  have sub := r.embed.trans r.system.sub
  have low := t.lower b (sub (s.delta (r.line (p.act x))))
    (sub (r.domain.sub (r.line (q.act x)))) short
  rw [s.eq _ (r.line (p.act x)),r.trace_at,r.trace_at,Complex.isometry_ofReal.dist_eq] at low
  refine low.trans ((mul_le_mul_of_nonneg_left (close x) (by positivity)).trans_eq ?_)
  rw [terminal,period,tolerance_cost,Nat.cast_add,add_sub_cancel_left,period]

theorem Solves.recovered (s : t.Solves a b P) (v : t.Solves a' b' Q)
    (short : b.length ≤ m) (short' : b'.length ≤ m) (len : p.length ≤ m)
    (pos : 0 < k)
    (close : ∀ x : unitInterval, dist (a.act (p.act x)) (b.act (q.act x)) ≤
      period (t.terminal m k))
    (close' : ∀ x : unitInterval, dist (a'.act (p.act x)) (b'.act (q.act x)) ≤
      period (t.terminal m k)) :
    ∀ z ∈ r.Ω, ‖P z-Q z‖ ≤ period k := by
  have main : Zeros.Bounded r.Δ (fun z => P z-Q z) ((2:ℝ)^1) := by
    refine ⟨by norm_num,s.analytic.differentiableOn.sub v.analytic.differentiableOn,?_⟩
    intro z hz
    have full := norm_sub_le_norm_sub_add_norm_sub (P z) z (Q z)
    rw [norm_sub_rev z] at full
    linarith only [full,s.near z hz,v.near z hz,History.Jet.unit t.J,pow_one (2:ℝ)]
  obtain ⟨u,base,cover⟩ := t.segment p len
  intro z hz
  refine t.narrow (t.D*m) k pos u (subset_closure base) _ main ?_ z (subset_closure hz)
  intro y hy
  obtain ⟨x,rfl⟩ := cover _ hy
  have h := dist_triangle_right (P (p.act x:ℝ)) (Q (p.act x:ℝ)) ((q.act x:ℝ):ℂ)
  rw [←dist_eq_norm]
  apply (h.trans (add_le_add (s.near_suffix short close x)
    (v.near_suffix short' close' x))).trans_eq
  rw [← two_mul,Ball.period_double]
  rfl

theorem Solves.moves (s : t.Solves a b P)
    (big : ∃ x : unitInterval, period k < dist (a.act x) (b.act x)) :
    Moves r.Ω (Lift.line unitInterval) P ((1/2:ℝ)^k) := by
  obtain ⟨x,hx⟩ := big
  refine ⟨s.analytic.mono r.domain.sub,x.val,⟨_,x.property,rfl⟩,?_⟩
  have sub := r.embed.trans r.system.sub
  have low : dist (r.read b (P x)) (r.read b x) ≤ dist (P x) x :=
    History.nonexpanding r.system _ _ (sub (s.delta (r.line x))) (sub (r.domain.sub (r.line x)))
  rw [s.eq _ (r.line x),r.trace_at,r.trace_at,Complex.isometry_ofReal.dist_eq] at low
  rw [← tolerance_nat,←dist_eq_norm]
  exact hx.trans_le low

end Fees
end Atlas
end DistinctPressure.PacketGain.Guarding
