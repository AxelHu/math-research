import HolomorphicOverlaps.PlanePrefix

/-!
# A common margin for the comparison boundaries and primitive letters
-/

noncomputable section
namespace HolomorphicOverlaps.Packet
open AnalyticOverlaps.Field Set Metric Filter Topology

variable {ι : Type*} {D Ω K L : Set ℂ} {φ : ι → ℂ → ℂ}
variable {δ : ℝ} {m : ℕ} {w : List (Packet ι)}

def safe (D : Set ℂ) (φ : ι → ℂ → ℂ) (w : List (Packet ι)) (K : Set ℂ) : Prop :=
  ∃ U M, IsOpen U ∧ K ⊆ U ∧ U ⊆ domain D w ∧ IsCompact M ∧ M ⊆ D ∧
    (∀ x ∈ U, Walk D φ (code w) x (eval w x)) ∧ PrefixBound D φ (code w) U M ∧
      ∀ u v, w = u ++ v → MapsTo (eval u) U M

theorem valid.safe_on (h : valid Ω φ L δ m w) (ctx : Stage Ω φ D L)
    (hg : ∀ i, Regular Ω (φ i))
    (hc : IsCompact K) (hk : K ⊆ domain D w) : safe D φ w K := by
  obtain ⟨r, hr, hsub⟩ := hc.exists_cthickening_subset_open (h.open_domain ctx) hk
  have hw (x : ℂ) (hx : x ∈ cthickening r K) : Walk D φ (code w) x (eval w x) :=
    (h.itinerary ctx (hsub hx)).2.2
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
  have hx' := ((h.prefix he).itinerary ctx (domain_prefix he (hsub (ht hx)))).2.2.endpoint.1
  rw [← hx']
  exact hp (code u) (code v) he' (ht hx)

lemma valid.lower (h : valid Ω φ L δ m w) (ctx : Stage Ω φ D L)
    (hc : IsCompact K) (hk : K ⊆ domain D w) :
    ∀ᶠ c : ℝ in 𝓝[>] 0, LowerOn K (eval w) c ∧ ∀ z ∈ K, c ≤ ‖deriv (eval w) z‖ := by
  by_cases he : K.Nonempty
  · have ha := (h.analytic ctx).mono hk
    obtain ⟨k, hk', hl⟩ := compact_lower hc he ha ((h.univalent ctx).mono hk)
      (fun _ hz => h.noncritical ctx (hk hz))
    obtain ⟨z, hz, hmin⟩ := hc.exists_isMinOn he ha.deriv.continuousOn.norm
    have hp := norm_pos_iff.mpr (h.noncritical ctx (hk hz))
    filter_upwards [Ioo_mem_nhdsGT hk', Ioo_mem_nhdsGT hp] with c hc' hc''
    refine ⟨?_, fun _ hu => hc''.2.le.trans (hmin hu)⟩
    intro x hx y hy
    exact (mul_le_mul_of_nonneg_right hc'.2.le (norm_nonneg _)).trans (hl _ hx _ hy)
  exact Eventually.of_forall fun _ =>
    ⟨fun x hx => (he ⟨x, hx⟩).elim, fun x hx => (he ⟨x, hx⟩).elim⟩

end HolomorphicOverlaps.Packet
