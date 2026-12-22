import CutOverlaps.HistoryComplexPad
import CutOverlaps.HistoryComplexCrowding

/-! For a nonreal multiplier with no common affine coordinate, the
absolute-precision estimate gives the full section law on the complex
compact core. The crowding hypothesis is on an arbitrary invariant
compact observation inside the smaller open domain. -/
noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open scoped Classical
namespace CutOverlaps.History

open Components

variable {A : Type*} {φ : A → ℂ → ℂ} {K V U W Ω Δ E : Set ℂ}
    {F H : ℂ → ℂ} {o : ℂ} {w : List A}

theorem complex_sections [Fintype A] [Nonempty A] [CompactSpace K] [CompactSpace U]
    (sys : RegularSystem φ K V) (q : RegularSystem φ U V)
    (inter : (interior K).Nonempty) (eye : K ⊆ Ω)
    (dom : DomainSystem Ω W φ) (near : Neighborhood Ω Δ φ)
    (embed : Δ ⊆ U) (observe : K ⊆ W) (inside : U ⊆ W)
    (sub : W ⊆ V) (conn : IsPreconnected W)
    (system : NonrealSystem Ω φ w o)
    (compact : IsCompact E) (live : E.Nonempty) (seen : E ⊆ Ω)
    (inv : ∀ i, MapsTo (φ i) E E) (crowd : Products.Crowding φ E) :
    ∃ B c₀ : ℝ, ∃ ℓ : ℕ, 1 ≤ B ∧ 0 < c₀ ∧ 0 < ℓ ∧ SectionLaw sys.extension B c₀ ℓ := by
  obtain ⟨C,link⟩ := complex_bridge sys q inter (eye.trans subset_closure)
    dom.ambient conn observe inside sub
  have supp := dom.suppression_of_failure system compact live seen inv
    (no_lower_complex live crowd) near.outer near.contains
  exact sections sys.extension near ⟨o,system.center⟩ embed link supp

theorem local_nonreal_sections [Fintype A] [Nonempty A] [CompactSpace K]
    (sys : RegularSystem φ K V) (inter : (interior K).Nonempty) (conn : IsPreconnected K)
    (ambient : IsOpen Δ) (ke : K ⊆ Δ)
    (system : ∀ Ω : Set ℂ, K ⊆ Ω → Ω ⊆ Δ → IsOpen Ω → IsPreconnected Ω →
      (∀ i, MapsTo (φ i) Ω Ω) → NonrealSystem Ω φ w o)
    (compact : IsCompact E) (live : E.Nonempty) (seen : E ⊆ K)
    (inv : ∀ i, MapsTo (φ i) E E) (crowd : Products.Crowding φ E) :
    ∃ B c₀ : ℝ, ∃ ℓ : ℕ, 1 ≤ B ∧ 0 < c₀ ∧ 0 < ℓ ∧ SectionLaw sys.extension B c₀ ℓ := by
  have ck := isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace K)
  obtain ⟨Ω,W,O,U,inΩ,sub,dom,near,embed,hU,observe,inside,wv,wc,q⟩ :=
    complex_pad sys ck (live.mono seen) conn ambient ke
  letI : CompactSpace U := isCompact_iff_compactSpace.mp hU
  exact complex_sections sys q inter inΩ dom near embed observe inside wv wc
    (system Ω inΩ sub dom.domain dom.connected near.maps)
    compact live (seen.trans inΩ) inv crowd

end CutOverlaps.History
