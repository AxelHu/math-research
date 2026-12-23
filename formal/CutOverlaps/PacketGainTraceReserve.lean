import CutOverlaps.PacketGainTraceSpell

/-! Choose the uniform slot law and all geometric constants
once for a given system, before any old alphabet is reused. -/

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
variable (r : Atlas G)
open MeasureTheory ProbabilityTheory History.Cylinder

structure Reserve where
  S : SlotLaw G
  δ : ℝ
  M : ℕ
  c : ℝ
  hp : 0 < M
  pay : 0 < c
  fees : r.Fees δ
  B : S.A → ℂ → ℂ
  spells : ∀ u, EqOn (B u) (r.read (S.letter u)) r.Δ
  prices : ∀ [DecidableEq S.A], Charge r.Ω (Lift.line unitInterval) B δ M c
  fair : ∀ u, S.ν.real {u} = (Fintype.card S.A:ℝ)⁻¹

theorem reserve : Nonempty r.Reserve := by
  obtain ⟨ℓ,rates,hℓ⟩ := (r.charges.and (eventually_gt_atTop 0)).exists
  let i := Classical.arbitrary σ
  let n := Fintype.card (Word σ ℓ)
  letI : NeZero n := ⟨Fintype.card_pos.ne'⟩
  let e : Word σ ℓ ≃ Fin n := Fintype.equivFin _
  choose f hf using fun u => r.spelling_at i e u
  let S : SlotLaw G := { A := Fin n, ν := coin n, length := ℓ, positive := hℓ, spell := f }
  obtain ⟨δ,hδ,M,hM,c,hc,price⟩ := rates (Fin n) (History.codec i e)
  obtain ⟨fees⟩ := r.fees hδ
  refine ⟨S,δ,M,c,hM,hc,fees,(History.codec i e).map r.φ,hf,?_,?_⟩
  · intro inst
    rw [Subsingleton.elim inst (instDecidableEqFin n)]
    exact price
  intro u
  change (coin n).real {u} = (Fintype.card (Fin n):ℝ)⁻¹
  rw [measureReal_def,coin,uniformOn_univ]
  simp

end Atlas
end DistinctPressure.PacketGain.Guarding
