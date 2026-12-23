import CutOverlaps.PacketGainTraceBroad

/-! Solving for near-identity states of actual prefixes. The
same threshold is used for all cuts of a product. -/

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

def need (m : ℕ) := t.C*(t.D*m+t.J)

structure Solves (a b : Piece G) (P : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ P r.Δ
  near : ∀ z ∈ r.Δ, ‖P z - z‖ ≤ period t.J
  eq : ∀ z ∈ r.Ω, r.read b (P z) = r.read a z

theorem solve (len : a.length = b.length) (short : a.length ≤ m)
    (close : ∀ x : unitInterval, dist (a.act x) (b.act x) ≤ period (t.need m)) :
    ∃ P, t.Solves a b P := by
  have pos := Nat.add_pos_right (t.D*m) t.fine
  have cm := t.complex_close len pos close
  have base : dist (multiply r.system.inner a.length (path a))
      (multiply r.system.inner a.length (path b)) ≤ period (t.D*m+t.J) := by
    apply (r.system.close _ _ _ (period_pos _).le).mpr
    intro z hz
    have eq := cm z hz
    unfold read at eq
    rwa [←len] at eq
  have price : t.D*a.length ≤ t.D*m := Nat.mul_le_mul_left _ short
  have lift : Branch r.system.extension a.length (path a) (path b) (period t.J) := by
    apply t.inverse.branch
    · exact base.trans (History.Jet.anti (price.trans (Nat.le_add_right _ _)))
    refine (mul_le_mul_of_nonneg_left base (by positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) price)
      (period_pos _).le).trans_eq ?_
    rw [period,period,tolerance_cost,Nat.cast_add,add_sub_cancel_left]
  obtain ⟨P,sol,near⟩ := History.solve r.system lift
  refine ⟨P,sol.analytic.mono r.inner,fun z hz => near _ (r.embed hz),?_⟩
  intro z hz
  have eq := sol.identifies _ (r.embed (r.domain.sub hz))
  unfold read
  rwa [←len]

variable {t} {P Q : ℂ → ℂ}

theorem Solves.delta (s : t.Solves a b P) : MapsTo P r.Ω r.Δ :=
  fun z hz => t.safe _ hz _ (s.near z (r.domain.sub hz))

theorem Solves.unique (x : t.Solves a b P) (y : t.Solves a b Q) : EqOn P Q r.Ω := by
  intro z hz
  have sub := r.embed.trans r.system.sub
  exact History.injective_word r.system b.length (path b) (sub (x.delta hz)) (sub (y.delta hz))
    ((x.eq _ hz).trans (y.eq _ hz).symm)

theorem Solves.step (x : t.Solves a b P) (y : t.Solves (a.join p) (b.join p) Q)
    {z : ℂ} (hz : z ∈ r.Ω) :
    P (r.read p z) = r.read p (Q z) := by
  have h : MapsTo (r.read p) r.Ω r.Ω := compose_invariant r.domain.maps _ _
  have sub := r.embed.trans r.system.sub
  apply History.injective_word r.system b.length (path b) (sub (x.delta (h hz)))
    (sub (r.stable _ (y.delta hz)))
  change r.read b (P (r.read p z)) = r.read b (r.read p (Q z))
  rw [x.eq _ (h hz), ←r.join b p (y.delta hz),y.eq z hz,r.join a p (r.domain.sub hz)]

end Fees
end Atlas
end DistinctPressure.PacketGain.Guarding
