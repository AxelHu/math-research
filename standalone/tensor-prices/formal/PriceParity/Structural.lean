module
public import PriceParity.Bijection

@[expose] public section

/-!
# Matching every nonlinear factor at a positive power
-/

namespace PhasePrices.Parity

noncomputable section
open Finset Module Submodule

universe u

variable {K : Type u} {I J : Type*} [Field K] [Fintype I] [Fintype J] [Nonempty J]
    {U X Y Z : Type u} [AddCommGroup U] [Module K U]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z] {L : J → I → K}

variable {x y : States L} {m : ℕ}

theorem power_bijection {p : Presentation x} {q : Presentation y}
    (hp : p.prepared) (hq : q.prepared) (h : m • x = m • y) :
    ∃ σ : (Fin m × p.indices) ≃ (Fin m × q.indices),
      ∀ i, MatchAt (m • x) (p.part i.2) (q.part (σ i).2) := by
  obtain ⟨z,hz,⟨r⟩⟩ := p.frame m
  obtain ⟨v,hv,⟨s⟩⟩ := q.frame m
  obtain ⟨e,t,he⟩ := (code_eq L z v).mp (hz.trans (h.trans hv.symm))
  obtain ⟨σ,hσ⟩ := r.bijection he s (fun i => p.atom i.2) (fun i => q.atom i.2)
    (fun i => hp i.2) (fun i => hq i.2)
  exact ⟨σ,fun i => hz ▸ hσ i⟩

def RemainderLaw (L : J → I → K) : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ {x y : States L} (p : Presentation x) (q : Presentation y),
    p.prepared → q.prepared → m • x = m • y → SamePairing L p.quad q.quad

theorem matching (hr : RemainderLaw L) : Matching L := by
  intro n hn v w he
  obtain ⟨p,hp⟩ := prepare v
  obtain ⟨q,hq⟩ := prepare w
  obtain ⟨σ,hσ⟩ := power_bijection hp hq he
  exact ⟨p,q,⟨hr n hn p q hp hq he,σ,hσ⟩⟩


end
end PhasePrices.Parity
