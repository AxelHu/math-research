import CutOverlaps.HistorySurface

/-! Local versions of the prefix and compact lower bounds in PlaneSafe.
No motion hypothesis is needed for these postcomposition estimates. -/
noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open scoped Classical
namespace CutOverlaps.History

open HolomorphicOverlaps.Packet
namespace Surface

variable {ι : Type*} {Ω D L : Set ℂ} {φ : ι → ℂ → ℂ} {δ : ℝ} {m : ℕ}
    {w : List (Packet ι)} {x : ℂ} (ctx : Surface Ω φ D L)
include ctx

variable {K : Set ℂ}

theorem safe_on (h : valid Ω φ L δ m w)
    (hg : ∀ i, Regular Ω (φ i))
    (hc : IsCompact K) (hk : K ⊆ domain D w) : safe D φ w K := by
  obtain ⟨r, hr, hsub⟩ := hc.exists_cthickening_subset_open (ctx.open_domain h) hk
  have hw (x : ℂ) (hx : x ∈ cthickening r K) : Walk D φ (code w) x (eval w x) :=
    (ctx.itinerary h (hsub hx)).2.2
  have hs := ctx.guard.trans ctx.outer
  have hφ (i : ι) : Regular D (φ i) :=
    ⟨(hg i).analytic.mono hs, ctx.invariant i, fun z hz => (hg i).noncritical z (hs hz)⟩
  obtain ⟨M, hm, hd, hp⟩ := compact_bound ctx.inner hφ (fun i => (ctx.injective i).mono hs)
    (code w) hc.cthickening (fun x hx => ⟨_, hw x hx⟩)
  have ht := thickening_subset_cthickening r K
  refine ⟨thickening r K, M, isOpen_thickening, self_subset_thickening hr _,
    ht.trans hsub, hm, hd, fun x hx => hw x (ht hx),
    fun u v he => (hp u v he).mono_left ht, ?_⟩
  intro u v he x hx
  have he' : code w = code u ++ code v := by rw [he, code, List.flatMap_append]; rfl
  have hx' := (ctx.itinerary (h.prefix he) (domain_prefix he (hsub (ht hx)))).2.2.endpoint.1
  rw [← hx']
  exact hp (code u) (code v) he' (ht hx)

lemma lower (h : valid Ω φ L δ m w)
    (hc : IsCompact K) (hk : K ⊆ domain D w) :
    ∀ᶠ c : ℝ in 𝓝[>] 0, LowerOn K (eval w) c ∧ ∀ z ∈ K, c ≤ ‖deriv (eval w) z‖ := by
  by_cases he : K.Nonempty
  · have ha := (ctx.analytic h).mono hk
    obtain ⟨k, hk', hl⟩ := compact_lower hc he ha ((ctx.univalent h).mono hk)
      (fun _ hz => ctx.noncritical h (hk hz))
    obtain ⟨z, hz, hmin⟩ := hc.exists_isMinOn he ha.deriv.continuousOn.norm
    have hp := norm_pos_iff.mpr (ctx.noncritical h (hk hz))
    filter_upwards [Ioo_mem_nhdsGT hk', Ioo_mem_nhdsGT hp] with c hc' hc''
    refine ⟨?_, fun _ hu => hc''.2.le.trans (hmin hu)⟩
    intro x hx y hy
    exact (mul_le_mul_of_nonneg_right hc'.2.le (norm_nonneg _)).trans (hl _ hx _ hy)
  exact Eventually.of_forall fun _ =>
    ⟨fun x hx => (he ⟨x, hx⟩).elim, fun x hx => (he ⟨x, hx⟩).elim⟩

end Surface
end CutOverlaps.History
