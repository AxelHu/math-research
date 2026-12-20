import HolomorphicOverlaps.PlaneFamilies

/-!
# Conditional returns for a nonaffine holomorphic system with a nonreal multiplier

The invariant set used to detect small word gaps and the compact
set used to test displacements may be different. No coordinates,
comparison lists or geometric obstruction are part of these statements.
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field Set Filter

variable {ι : Type*} [Finite ι] {Ω V K J : Set ℂ} {φ : ι → ℂ → ℂ}
  {f : List ι} {o : ℂ} {p q : ℕ → List ι}

theorem DomainSystem.returns_of_failure (h : DomainSystem Ω V φ)
    (g : NonrealSystem Ω φ f o) (hK : IsCompact K) (hne : K.Nonempty)
    (hk : K ⊆ Ω) (hv : ∀ i, MapsTo (φ i) K K) (hf : ¬ ExponentialLower φ K)
    (hJ : IsCompact J) (hj : J ⊆ Ω) : ReturnFamily Ω J φ :=
  (h.from_failure Four.Label g hK hne hk hv hf).returns g.center h.connected hJ hj

theorem DomainSystem.returns_of_gap (h : DomainSystem Ω V φ)
    (g : NonrealSystem Ω φ f o) (hK : IsCompact K) (hne : K.Nonempty)
    (hk : K ⊆ Ω) (hv : ∀ i, MapsTo (φ i) K K)
    (heq : ∀ j, (p j).length = (q j).length)
    (hlog : Tendsto (fun j => -Real.log (wordGap φ K (p j) (q j)) / (p j).length)
      atTop atTop) (hJ : IsCompact J) (hj : J ⊆ Ω) :
    ReturnFamily Ω J φ :=
  (h.from_gap Four.Label g hK hne hk hv heq hlog).returns g.center h.connected hJ hj

end HolomorphicOverlaps
