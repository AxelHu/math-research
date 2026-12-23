import CutOverlaps.PacketGainCosts
import CutOverlaps.PacketGainProfile

/-! A direct report of the separated target at one finite level
is enough. Neither a dimension estimate for the record law nor a
mean Lyapunov comparison is assumed. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Defect Angles Line

variable {α : Type*} [Monoid α] {S : Pressure.System α}
    {K : Set unitInterval} {p : ℕ → α → ℝ}

def Direct (S : Pressure.System α) (K : Set unitInterval) (p : ℕ → α → ℝ) : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < 1/2 → ∀ τ : ℝ, 0 < τ →
    ∃ (n v : ℕ) (q : Source K) (u : q.A → Scale.Support S n), 0 < n ∧
      (∀ x, q.ν.real (u ⁻¹' {x}) = Scale.law S n (p n) x) ∧
      entropy q.paths univ (symbol u) (location q.model v) ≤ θ*n + τ*n ∧
      ∀ a, ∀ x ∈ Line.segment, Source.loss (q.f a) x ≤
        Pressure.loss S.scale (u a).val + (3*θ*n*(-Pressure.bits S.lo) + τ*n)

theorem Direct.single (h : Direct S K p) (compact : IsCompact K) (live : K.Nonempty) :
    SingleRead S (dimH K).toReal p := by
  intro θ hθ small τ ht
  obtain ⟨n,v,q,u,pos,law,posterior,charge⟩ := h θ hθ small τ ht
  refine ⟨n,q.data.information,q.data.lyapunov,pos,q.below compact live,
    single_target q.ν q.model u law posterior,?_⟩
  rw [add_assoc]
  exact q.first_cost u law charge

end DistinctPressure.PacketGain
