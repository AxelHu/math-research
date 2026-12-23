import CutOverlaps.PlaceSelectShieldSolve

/-! Two successful collisions with the same remaining suffix determine
the same state up to the requested terminal tolerance. -/
noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open DistinctPressure.PacketGain.Guarding
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets.Shield

variable {A : Type*} [Fintype A] [Nonempty A] {I V U W Ω Δ K : Set ℂ} {φ : A → ℂ → ℂ}
    {o : ℂ} {f : List A}

open MobiusOverlaps.Cuts

namespace Context
variable {r : Context φ I}
namespace Fees
variable {δ : ℝ} {a b p : List A} {m k : ℕ} (t : r.Fees δ)

omit [Fintype A]

def terminal (m k : ℕ) := t.D*m+(t.amplify m k+1)

variable {t} {P Q : ℂ → ℂ} {a' b' q : List A}

local notation "run" => RealMultipliers.word φ

theorem Solves.near_suffix (s : t.Solves a b P) (short : b.length ≤ m)
    (close : ∀ x ∈ I, dist (run a (run p x)) (run b (run q x)) ≤
      period (t.terminal m k)) (x : ℂ) (hx : x ∈ I) :
    dist (P (run p x)) (run q x) ≤ period (t.amplify m k + 1) := by
  have sub := r.embed.trans r.system.sub
  have hp := r.eye (r.keep p hx)
  have low := t.lower b (sub (s.delta hp)) (r.local_in (r.keep q hx)) short
  rw [s.eq _ hp] at low
  refine low.trans ((mul_le_mul_of_nonneg_left (close x hx) (by positivity)).trans_eq ?_)
  rw [terminal,period,tolerance_cost,Nat.cast_add,add_sub_cancel_left,period]

theorem Solves.recovered (s : t.Solves a b P) (v : t.Solves a' b' Q)
    (short : b.length ≤ m) (short' : b'.length ≤ m) (len : p.length ≤ m)
    (pos : 0 < k)
    (close : ∀ x ∈ I, dist (run a (run p x)) (run b (run q x)) ≤ period (t.terminal m k))
    (close' : ∀ x ∈ I, dist (run a' (run p x)) (run b' (run q x)) ≤ period (t.terminal m k)) :
    ∀ z ∈ r.Ω, ‖P z-Q z‖ ≤ period k := by
  have main : Zeros.Bounded r.Δ (fun z => P z-Q z) ((2:ℝ)^1) := by
    refine ⟨by norm_num,s.analytic.differentiableOn.sub v.analytic.differentiableOn,?_⟩
    intro z hz
    have full := norm_sub_le_norm_sub_add_norm_sub (P z) z (Q z)
    rw [norm_sub_rev z] at full
    linarith only [full,s.near z hz,v.near z hz,History.Jet.unit t.J,pow_one (2:ℝ)]
  have base := r.eye (r.keep p r.zero)
  intro z hz
  refine t.narrow (t.D*m) k pos _ (subset_closure base) _ main ?_ z (subset_closure hz)
  intro y hy
  obtain ⟨x,hx,rfl⟩ := t.cover p len hy
  have h := dist_triangle_right (P (run p x)) (Q (run p x)) (run q x)
  rw [←dist_eq_norm]
  apply (h.trans (add_le_add (s.near_suffix short close x hx)
    (v.near_suffix short' close' x hx))).trans_eq
  rw [← two_mul,Ball.period_double]
  rfl

theorem Solves.moves (s : t.Solves a b P)
    (big : ∃ x ∈ I, period k < dist (run a x) (run b x)) :
    Moves r.Ω I P ((1/2:ℝ)^k) := by
  obtain ⟨x,hx,large⟩ := big
  refine ⟨s.analytic.mono r.domain.sub,x,hx,?_⟩
  have sub := r.embed.trans r.system.sub
  have low := History.nonexpanding r.system b.length (extend b.get)
    (sub (s.delta (r.eye hx))) (r.local_in hx)
  rw [path_word,s.eq _ (r.eye hx)] at low
  rw [← tolerance_nat,←dist_eq_norm]
  exact large.trans_le low

end Fees
end Context

end CutOverlaps.History.Sets.Shield
