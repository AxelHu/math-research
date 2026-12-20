import AnalyticOverlaps.FieldSequence

/-!
# From small analytic comparisons to constant translations

The domain Ψ for the auxiliary binary words may be a small disk
around zero. Realization of the final two positive words and their
infinitesimal translations takes place on the full domain Ω.
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology

variable {ι : Type*} {φ : ι → ℂ → ℂ} {p q : ℕ → List ι}
variable {Ω Ψ J : Set ℂ} {W : MapSeq} {R r a σ d ρ D : ℝ}
variable {v : Bool → List ι} {ℓ : ℕ} {i : ι}

/-- The extended comparisons, with their actual lengths. The two
uniform estimates on the full comparison disk are in Translations. -/
def Realized (φ : ι → ℂ → ℂ) (p q : ℕ → List ι) (W : MapSeq)
    (Ω J : Set ℂ) (ℓ : ℕ) (R : ℝ) : Prop :=
  ∃ (x : ℕ → ℂ) (c k : ℕ) (t : ℕ → List ι) (G U V : MapSeq),
    Observes W x J ∧ 0 < c ∧ 0 < k ∧
    (∀ j, (t j).length = (k + ℓ) * depth (scaleBudget c (observation W x) j)) ∧
    (∀ j, EqOn (word φ (t j)) (G j) Ω) ∧
    Translations (word φ ∘ p) (word φ ∘ q) W G U V R ∧
    WordRatios φ (fun j => t j ++ p j) (fun j => t j ++ q j) U V Ω

theorem local_translations (hB : Blocks (word φ ∘ v) Ψ σ ρ D)
    (hS : Separated (word φ ∘ v) J σ d) (hv : ∀ s, (v s).length = ℓ)
    (ho : IsOpen Ω) (hR : 0 < R) (hΩ : Ω ⊆ closedBall 0 R)
    (hr : 0 < r) (hc : IsCompact J) (hJ : J ⊆ closedBall 0 r)
    (hsub : J ⊆ Ψ) (hΨ : Ψ ⊆ closedBall 0 (2 * r))
    (hi : Branch Ω (φ i)) (hlin : ∀ z ∈ Ω, φ i z = (a : ℂ) * z)
    (ha : 0 < |a|) (ha' : |a| < 1)
    (he : ∀ j, (p j).length = (q j).length)
    (h : ∀ᶠ j : ℕ in atTop,
      SmallComparison (word φ (p j)) (word φ (q j)) (W j) Ψ J r)
    (hu : TendstoUniformlyOn W (fun _ => 0) atTop J) :
    Realized φ p q W Ω J ℓ R := by
  obtain ⟨c, b, hc', hb, hb', hs⟩ := automatic_budgets hS.distinct hr
  obtain ⟨x, hx, hz⟩ := hs (word φ ∘ p) (word φ ∘ q) W Ψ J hc hJ hsub hΨ h hu
  obtain ⟨δ, hδ, hroom⟩ := hc.exists_cthickening_subset_open hB.open_domain hsub
  have hmap (u : ℂ) (hu : u ∈ J) : closedBall u δ ⊆ Ψ :=
    (closedBall_subset_cthickening hu δ).trans hroom
  let n := scaleBudget c (observation W x)
  have hn : Tendsto n atTop atTop := scaleBudget_limit hx hc'
  obtain ⟨k, w, U, V, hk, ht⟩ :=
    constant_translation hB hS hR hδ hmap ha ha' hb.le hb' hn hz
  let t := fun j => zoomList v i k (depth (n j)) (w j)
  let G := fun j => zoomWord (word φ ∘ v) (a ^ k) (depth (n j)) (w j)
  have hlist (j : ℕ) : EqOn (word φ (t j)) (G j) Ω := word_zoomList hi hlin (w j)
  exact ⟨x, c, k, t, G, U, V, hx, hc', hk, fun j => zoomList_length hv (w j),
    hlist, ht, ht.wordRatios ho hΩ he hlist⟩

end AnalyticOverlaps.Field
