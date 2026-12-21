import CutOverlaps.IntervalSystem

/-! For holomorphic generators we start with a compact core
in the chosen coordinate, after any necessary blocking. The
readings use the plane, or one real coordinate if the invariant
set already lies on the real axis. -/

noncomputable section
open Set MobiusOverlaps.Cuts
namespace CutOverlaps.Components.Realized

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] {g : A → ℂ → ℂ} {I Ω : Set ℂ}

theorem plane (compact : IsCompact I) (live : I.Nonempty) (openΩ : IsOpen Ω) (sub : I ⊆ Ω)
    (forward : ∀ a, MapsTo (g a) I (interior I))
    (strict : ∀ a, ∀ x ∈ I, ∀ y ∈ I, x ≠ y → dist (g a x) (g a y) < dist x y)
    (small : ∀ a, ∀ x ∈ I, ‖deriv (g a) x‖ < 1)
    (inj : ∀ a, InjOn (g a) Ω) (smooth : ∀ a, DifferentiableOn ℂ (g a) Ω) :
    ∃ r : Realized g I Bool, r.core = I ∧ r.outer ⊆ Ω := by
  obtain ⟨J,hJ,r⟩ := complex_enlargement compact openΩ sub forward strict small inj smooth
  letI : CompactSpace I := isCompact_iff_compactSpace.mp compact
  obtain ⟨x,hx⟩ := live
  let s := r.shrinking.plane ⟨x,hx⟩ isometry_subtype_coe
  exact ⟨⟨I,J,Subset.rfl,r,s,fun w => (s.point w).property,r.same⟩,rfl,hJ⟩

theorem axis (compact : IsCompact I) (openΩ : IsOpen Ω) (sub : I ⊆ Ω)
    (forward : ∀ a, MapsTo (g a) I (interior I))
    (strict : ∀ a, ∀ x ∈ I, ∀ y ∈ I, x ≠ y → dist (g a x) (g a y) < dist x y)
    (small : ∀ a, ∀ x ∈ I, ‖deriv (g a) x‖ < 1)
    (inj : ∀ a, InjOn (g a) Ω) (smooth : ∀ a, DifferentiableOn ℂ (g a) Ω)
    {K : Set ℂ} (closed : IsClosed K) (live : K.Nonempty) (inside : K ⊆ I)
    (inv : ∀ a, MapsTo (g a) K K) (real : ∀ x ∈ K, x.im = 0) :
    ∃ r : Realized g I Unit, r.core = I ∧ r.outer ⊆ Ω ∧
      ∀ w, (r.observation.point w).val ∈ K := by
  obtain ⟨J,hJ,r⟩ := complex_enlargement compact openΩ sub forward strict small inj smooth
  letI : CompactSpace I := isCompact_iff_compactSpace.mp compact
  obtain ⟨x,hx⟩ := live
  let x₀ : I := ⟨x,inside hx⟩
  let W := (Subtype.val : I → ℂ) ⁻¹' K
  have closedW : IsClosed W := closed.preimage continuous_subtype_val
  have liveW : W.Nonempty := ⟨x₀,hx⟩
  have invW (a : A) : MapsTo (r.inner a).map W W := fun _ h => inv a h
  let s := r.shrinking.axis x₀ isometry_subtype_coe closedW liveW invW
    (fun _ h => real _ h)
  exact ⟨⟨I,J,Subset.rfl,r,s,fun w => (s.point w).property,r.same⟩,rfl,hJ,
    r.shrinking.in_closed x₀ closedW liveW invW⟩

end CutOverlaps.Components.Realized
