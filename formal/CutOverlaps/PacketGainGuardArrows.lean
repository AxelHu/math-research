import CutOverlaps.PacketGainGuardBalance

/-! Transfer the exact state identities to a supported graph.
The two labels need only be determined by the past and by the
future respectively, up to the stated errors. -/

noncomputable section
open AnalyticOverlaps.Guard Finset
open scoped Classical
namespace DistinctPressure.PacketGain.Guarding

open HolomorphicOverlaps HolomorphicOverlaps.Packet AnalyticOverlaps.Field
variable {I U : Type} [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U]
    {E : I → Prop} {p q : I → I} {v : U} {sym : I → U}

variable {Ω : Set ℂ} {B : U → ℂ → ℂ} {P Q : I → ℂ → ℂ} {σ ε : ℝ}

theorem Pairs.realized (m : Pairs E sym p q v) (h : 0 ≤ ε)
    (hp : Cell E p P Ω σ ε) (hq : Cell E q Q Ω σ ε)
    (step : ∀ i, E i → ∀ z ∈ Ω, P i (B (sym i) z) = B (sym i) (Q i z)) :
    Realized m.arrowsOnly Ω B (P ∘ Prod.fst) (Q ∘ Prod.fst) σ ε := by
  refine ⟨h,⟨fun i hi => hp.near _ (m.witness hi).1,?_⟩,
    ⟨fun i hi => hq.near _ (m.witness hi).1,?_⟩,fun i hi => step _ (m.witness hi).1⟩
  · intro i hi j hj eq
    apply hp.diameter _ (m.witness hi).1 _ (m.witness hj).1
    rw [← (m.witness hi).2.1, ← (m.witness hj).2.1,eq]
  · intro i hi j hj eq
    apply hq.diameter _ (m.witness hi).1 _ (m.witness hj).1
    rw [← (m.witness hi).2.2, ← (m.witness hj).2.2,eq]

def Charge (Ω K : Set ℂ) (B : U → ℂ → ℂ) (σ : ℝ) (M : ℕ) (cost : ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
    (E : I → Prop) (a : ℝ) (sym : I → U) (p q : I → I)
    (P Q : I → ℂ → ℂ) (k : ℕ),
    0 ≤ a → (∑ i, layer E a i) = 1 → 0 < k →
    Cell E p P Ω σ ((1/2:ℝ)^(M*k)) → Cell E q Q Ω σ ((1/2:ℝ)^(M*k)) →
    (∀ i, E i → ∀ z ∈ Ω, P i (B (sym i) z) = B (sym i) (Q i z)) →
    (∀ i, E i → Moves Ω K (Q i) ((1/2:ℝ)^k)) →
    cost ≤ fee (joint (layer E a) sym p) flat + fee (joint (layer E a) sym q) flat

end DistinctPressure.PacketGain.Guarding
