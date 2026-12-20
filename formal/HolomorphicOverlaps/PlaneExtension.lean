import HolomorphicOverlaps.PlaneBridge

/-!
# Passing from a common neighborhood of the closed domain to a return domain

The ambient set can be disconnected and can have an irregular boundary.
Only the component containing the closed physical domain is used.
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field Set Metric Filter Topology Function

variable {ι : Type*} {Ω V U : Set ℂ} {φ : ι → ℂ → ℂ} {o : ℂ}

structure DomainSystem (Ω V : Set ℂ) (φ : ι → ℂ → ℂ) : Prop where
  domain : IsOpen Ω
  connected : IsPreconnected Ω
  bounded : Bornology.IsBounded Ω
  ambient : IsOpen V
  wider : closure Ω ⊆ V
  analytic : ∀ i, AnalyticOnNhd ℂ (φ i) V
  injective : ∀ i, InjOn (φ i) V
  noncritical : ∀ i z, z ∈ closure Ω → deriv (φ i) z ≠ 0
  returns : ∀ i, MapsTo (φ i) (closure Ω) Ω

theorem DomainSystem.extend [Finite ι] (h : DomainSystem Ω V φ) (ho : o ∈ Ω)
    (hu : IsOpen U) (hk : closure Ω ⊆ U) :
    ∃ Δ, Neighborhood Ω Δ φ ∧ Δ ⊆ U := by
  let T := {x : ℂ | x ∈ V ∧ x ∈ U ∧ ∀ i, φ i x ∈ Ω ∧ deriv (φ i) x ≠ 0}
  have ht : closure Ω ⊆ interior T := by
    intro x hx
    rw [mem_interior_iff_mem_nhds]
    have hi : ∀ᶠ y in 𝓝 x, ∀ i, φ i y ∈ Ω ∧ deriv (φ i) y ≠ 0 := by
      apply eventually_all.mpr
      intro i
      have ha := h.analytic i
      exact ((ha x (h.wider hx)).continuousAt.eventually
        (h.domain.mem_nhds (h.returns i hx))).and
        ((ha.deriv x (h.wider hx)).continuousAt.eventually
          (isOpen_ne.mem_nhds (h.noncritical i x hx)))
    filter_upwards [h.ambient.mem_nhds (h.wider hx), hu.mem_nhds (hk hx), hi] with y hy hy' hi'
    exact ⟨hy, hy', hi'⟩
  let Δ := connectedComponentIn (interior T) o
  have hs : Δ ⊆ T := (connectedComponentIn_subset _ _).trans interior_subset
  have hd : closure Ω ⊆ Δ :=
    h.connected.closure.subset_connectedComponentIn (subset_closure ho) ht
  have hv : Δ ⊆ V := fun _ hx => (hs hx).1
  have hm (i : ι) : MapsTo (φ i) Δ Ω := fun _ hx => ((hs hx).2.2 i).1
  refine ⟨Δ, ⟨h.domain, h.bounded.isCompact_closure, isOpen_interior.connectedComponentIn,
    isPreconnected_connectedComponentIn, hd, ?_, fun i => (h.injective i).mono hv, hm⟩,
    fun _ hx => (hs hx).2.1⟩
  exact fun i => ⟨(h.analytic i).mono hv, (hm i).mono_right (subset_closure.trans hd),
    fun _ hx => ((hs hx).2.2 i).2⟩

end HolomorphicOverlaps
