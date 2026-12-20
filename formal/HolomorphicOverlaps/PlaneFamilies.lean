import HolomorphicOverlaps.PlaneFourSigns

/-!
# Finite conditional return estimates without a chart in the statement
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field AnalyticOverlaps.Guard Set Metric Filter Topology

variable {ι : Type*} {Ω Δ L K : Set ℂ} {φ : ι → ℂ → ℂ} {H : ℂ → ℂ}
  {o : ℂ} {f : List ι} {U : Type} {m : ℕ}

def ReturnLaw (Ω K : Set ℂ) (φ : ι → ℂ → ℂ) [DecidableEq U]
    (c : Coding ι U m) (α σ : ℝ) (M : ℕ) (cost : ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
    (w₀ : I → ℝ) (E : I → Prop) (n : ℕ) (J : Finset ℕ) (C : ℕ → Cut I),
    (∀ i, 0 ≤ w₀ i) → (∑ i, w₀ i) = 1 →
    (∃ p, ∀ i, (C 0).past i = p) → (∃ p, ∀ i, E i → (C n).label i = p) →
    J ⊆ Finset.range n →
    (∀ j < n, Packet.Paid Ω K φ c α σ M w₀ E (C j) (C (j+1)) (j ∈ J)) →
    probability w₀ E ≤ Real.exp (-(J.card * cost) / 2)

def ReturnFamily (Ω K : Set ℂ) (φ : ι → ℂ → ℂ) : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ (U : Type) [Fintype U] [DecidableEq U] (c : Coding ι U m),
    ∀ α > 0, ∃ σ > 0, ∃ M : ℕ, 0 < M ∧ ∃ cost > 0, ReturnLaw Ω K φ c α σ M cost

theorem OriginalDisks.returns (h : OriginalDisks Four.Label Ω φ f o) (ho : o ∈ Ω)
    (hc : IsPreconnected Ω) (hk : IsCompact K) (hs : K ⊆ Ω) :
    ReturnFamily Ω K φ := by
  obtain ⟨Δ, H, L, hΔ, hl, _, hu⟩ := h.calibrated ho
  have h₀ : 0 ∈ H '' Ω := ⟨o, ho, hl.origin⟩
  have hd := hl.toConformalMap.image_open hΔ.sub hΔ.domain
  obtain ⟨r, hr, hp⟩ := nhds_basis_closedBall.mem_iff.mp (hd.mem_nhds h₀)
  obtain ⟨e, he, ha, hh⟩ := hu 0 r (Four.row r) Four.inverse hp (Four.room hr)
    Four.ports.inverse Four.ports.distinct
  filter_upwards [hh 1 zero_lt_one] with m hm
  obtain ⟨W, a, _, _, hv⟩ := hm
  intro U hfin hdec c α hα
  obtain ⟨v, hη⟩ := hv U c α 1 hα zero_lt_one
  obtain ⟨M, hM, hg⟩ := v.rate Four.ports ha he hη hp hc hk hs
  refine ⟨v.σ, v.chart_bounds.radius, M, hM, _, v.bounds.positive, ?_⟩
  intro I hI hdecI hne w₀ E n J C hw ht hstart hend hJ hj
  exact hg.law C hw ht hstart hend hJ hj

end HolomorphicOverlaps
