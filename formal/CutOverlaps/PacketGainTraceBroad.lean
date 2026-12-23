import CutOverlaps.PacketGainTraceLowerBound

/-! A subword of a guard may have very small image. A single
continuation from this whole image suffices to detect the
prefix discrepancy at the adjacent selected slot. -/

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

theorem contrast (len : a.length = b.length) :
    Zeros.Bounded r.V (fun z => r.read a z - r.read b z) ((2:ℝ)^t.b) := by
  unfold read
  rw [len]
  exact Lift.contrast_bound r.system t.diameter _ _ _

def amplify (m k : ℕ) := t.C*(t.D*m+1)*k

theorem extend_back (len : a.length = b.length) (hk : 0 < k) (short : p.length ≤ m)
    (close : ∀ x : unitInterval, dist (a.act (p.act x)) (b.act (p.act x)) ≤
      period (t.amplify m k)) :
    ∀ x : unitInterval, dist (a.act x) (b.act x) ≤ period k := by
  obtain ⟨u,center,cover⟩ := t.segment p short
  have inside := r.domain.sub.trans r.embed
  have small (y : ℝ) (hy : y ∈ Icc u (u + period (t.D*m))) :
      ‖r.read a y - r.read b y‖ ≤ period (t.amplify m k) := by
    obtain ⟨x,rfl⟩ := cover _ hy
    rw [←dist_eq_norm,r.trace_at,r.trace_at,Complex.isometry_ofReal.dist_eq]
    exact close x
  intro x
  have h := t.broad _ _ hk u (inside center) _ (t.contrast len) small _ (inside (r.line x))
  rw [←dist_eq_norm,r.trace_at,r.trace_at,Complex.isometry_ofReal.dist_eq] at h
  exact h

theorem complex_close (len : a.length = b.length) (hk : 0 < k)
    (close : ∀ x : unitInterval, dist (a.act x) (b.act x) ≤ period (t.C*k)) :
    ∀ z ∈ r.U, dist (r.read a z) (r.read b z) ≤ period k := by
  have origin : (0:ℂ) ∈ r.U := by simpa using r.embed (r.domain.sub (r.line 0))
  intro z hz
  rw [dist_eq_norm]
  refine t.broad 0 k hk 0 (by simpa using origin) _ (t.contrast len) ?_ z hz
  intro x hx
  have hx' : x ∈ unitInterval := by simpa [period,tolerance,unitInterval] using hx
  rw [←dist_eq_norm,r.trace_at a ⟨x,hx'⟩,r.trace_at b ⟨x,hx'⟩,
    Complex.isometry_ofReal.dist_eq,Nat.zero_add,mul_one]
  exact close ⟨x,hx'⟩

end Fees
end Atlas
end DistinctPressure.PacketGain.Guarding
