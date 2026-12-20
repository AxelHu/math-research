import HolomorphicOverlaps.PlaneLabels

/-!
# Uniform secant bounds for the finite comparison alphabet
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field Set Metric Filter Topology Function

variable {ι U : Type*} {Ω D L : Set ℂ} {φ : ι → ℂ → ℂ} {m : ℕ}

structure GuardDomain (Ω D L : Set ℂ) (φ : ι → ℂ → ℂ) : Prop where
  compact : IsCompact L
  nonempty : L.Nonempty
  buffer : closure D ⊆ interior L
  subset : L ⊆ Ω
  letters : ∀ i, Regular Ω (φ i)
  injective : ∀ i, InjOn (φ i) Ω
  returns : ∀ i, MapsTo (φ i) D D

lemma GuardDomain.inner (h : GuardDomain Ω D L φ) : D ⊆ L :=
  subset_closure.trans (h.buffer.trans interior_subset)

def Coding.map (c : Coding ι U m) (φ : ι → ℂ → ℂ) (u : U) := word φ (c.decode u)

structure Secants (L : Set ℂ) (A : U → ℂ → ℂ) (B : ℝ) : Prop where
  positive : 0 < B
  upper : ∀ u x, x ∈ L → ∀ y ∈ L, ‖A u x - A u y‖ ≤ B * ‖x - y‖
  reverse : ∀ u x, x ∈ L → ∀ y ∈ L, ‖x - y‖ ≤ B * ‖A u x - A u y‖

theorem GuardDomain.secants [Finite U] (h : GuardDomain Ω D L φ) (c : Coding ι U m) :
    ∃ B, Secants L (c.map φ) B := by
  have he : ∀ᶠ B : ℝ in atTop, ∀ u, ∀ x ∈ L, ∀ y ∈ L,
      ‖c.map φ u x - c.map φ u y‖ ≤ B * ‖x - y‖ ∧
      ‖x - y‖ ≤ B * ‖c.map φ u x - c.map φ u y‖ := by
    apply eventually_all.mpr
    intro u
    have hr : Regular Ω (c.map φ u) := Regular.words h.letters (c.decode u)
    have ha := hr.analytic.mono h.subset
    have hi : InjOn (c.map φ u) Ω := word_injective h.letters h.injective _
    obtain ⟨M, _, hm⟩ := compact_upper h.compact ha
    obtain ⟨a, ha', hl⟩ := compact_lower h.compact h.nonempty ha (hi.mono h.subset)
      (fun z hz => hr.noncritical z (h.subset hz))
    filter_upwards [eventually_ge_atTop M, eventually_ge_atTop a⁻¹] with B hb hb'
    intro x hx y hy
    refine ⟨(hm y hy x hx).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _)),
      le_trans ?_ (mul_le_mul_of_nonneg_right hb' (norm_nonneg _))⟩
    exact (le_inv_mul_iff₀ ha').mpr (hl x hx y hy)
  obtain ⟨B, hp, hu⟩ := ((eventually_gt_atTop 0).and he).exists
  exact ⟨B, hp, fun u x hx y hy => (hu u x hx y hy).1,
    fun u x hx y hy => (hu u x hx y hy).2⟩

end HolomorphicOverlaps
