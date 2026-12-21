import CutOverlaps.IntervalMargin
import CutOverlaps.Realized

/-! The original interval may touch its images. The coding
takes values in the original interval even though the proof
uses a larger core, with a second enlargement for inverses. -/

noncomputable section
open Set MobiusOverlaps.Cuts
namespace CutOverlaps.Components.Realized

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] {g : A → ℝ → ℝ}

theorem interval {I : Set ℝ} (compact : IsCompact I) (convex : Convex ℝ I)
    (live : (interior I).Nonempty) (forward : ∀ a, MapsTo (g a) I I)
    (smooth : ∀ a, AnalyticOnNhd ℝ (g a) I)
    (nz : ∀ a, ∀ x ∈ I, deriv (g a) x ≠ 0)
    (small : ∀ a, ∀ x ∈ I, |deriv (g a) x| < 1) :
    ∃ r : Realized g I Unit, I ⊆ interior r.core ∧ Convex ℝ r.core := by
  obtain ⟨K,cK,convexK,inside,smoothK,J,r⟩ :=
    interval_margin compact convex forward smooth nz small
  letI : CompactSpace K := isCompact_iff_compactSpace.mp cK
  have sub : I ⊆ K := inside.trans interior_subset
  obtain ⟨x,hx⟩ := live
  let x₀ : K := ⟨x,sub (interior_subset hx)⟩
  let W := (Subtype.val : K → ℝ) ⁻¹' I
  have closed : IsClosed W := compact.isClosed.preimage continuous_subtype_val
  have liveW : W.Nonempty := ⟨x₀,show x ∈ I from interior_subset hx⟩
  have inv (a : A) : MapsTo (r.inner a).map W W := fun _ h => forward a h
  let s := r.shrinking.line x₀ isometry_subtype_coe
  exact ⟨⟨K,J,sub,r,s,fun w => r.shrinking.in_closed x₀ closed liveW inv w,
    r.original convexK.isPreconnected sub ⟨x,hx⟩ smoothK⟩,inside,convexK⟩

theorem unit_interval (forward : ∀ a, MapsTo (g a) (Icc 0 1) (Icc 0 1))
    (smooth : ∀ a, AnalyticOnNhd ℝ (g a) (Icc 0 1))
    (slope : ∀ a, ∀ x ∈ Icc 0 1, 0 < |deriv (g a) x| ∧ |deriv (g a) x| < 1) :
    ∃ r : Realized g (Icc 0 1) Unit, Icc 0 1 ⊆ interior r.core ∧ Convex ℝ r.core := by
  have live : (interior (Icc (0:ℝ) 1)).Nonempty := by
    rw [interior_Icc]
    exact nonempty_Ioo.mpr zero_lt_one
  exact interval isCompact_Icc (convex_Icc _ _) live forward smooth
    (fun a x hx => abs_pos.mp (slope a x hx).1) (fun a x hx => (slope a x hx).2)

end CutOverlaps.Components.Realized
