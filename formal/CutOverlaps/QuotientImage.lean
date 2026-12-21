import CutOverlaps.QuotientBounds

/-! Statement (3) in terms of the projected image measure.
The neighbourhood is described in operator norm. Any nearby
linear map works, in particular the projection of any nearby plane. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical RealInnerProductSpace Function
namespace CutOverlaps.Dictionary.Past.Quotient
open Transfer Packet Components Phase Dynamic
variable {A K : Type*} [Fintype K] [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (p : Process A)
    {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)


theorem quotient_image (Q : Endo K) :
    (Natural.image r norm p).map Q = p.law.map (shadow r norm Q) :=
  Measure.map_map Q.continuous.measurable (Natural.measurable r norm)

theorem nearby (hp : p.Positive) {V : Plane K} (inv : invariant s V)
    {E b : ℝ} (dim : Ball.Exact ((Natural.image r norm p).map (perpendicular V)) E)
    (below : b < E) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ H : ℝ, 0 < H → ∀ η : ℝ, 0 < η → ∀ᶠ k : ℕ in atTop,
      ∀ B : Endo K, ‖perpendicular V - B‖ ≤ δ →
        (Natural.image r norm p).real (centres (Natural.image r norm p) B k H b) ≤ η := by
  rw [quotient_image] at dim
  obtain ⟨δ,pos,run⟩ := neighbourhood p r norm hp inv.respects (projection_size _) dim below
  refine ⟨δ,pos,?_⟩
  intro H ph η pe
  filter_upwards [run (H+1) (by positivity) _ pe] with k hk B near
  have mq := B.continuous.measurable
  rw [image_real p r norm (measurable_centres _ _ mq _ _ _)]
  refine le_trans (measureReal_mono ?_) (hk B near)
  intro x hx
  have wide : H*period k < (H+1)*period k :=
    mul_lt_mul_of_pos_right (lt_add_one H) (period_pos k)
  exact lt_of_lt_of_le hx (mass_lt_open B p r norm mq wide x)

open Module

def imageGap (μ : Measure (Space K)) (s : A → RatioMark K) (D : ℝ) :=
  ∀ V : Plane K, V ≠ ⊥ → invariant s V →
    ∃ E : ℝ, D < (finrank ℝ V:ℝ) + E ∧ Ball.Exact (μ.map (perpendicular V)) E

theorem imageGap.toGap {D : ℝ} (h : imageGap (Natural.image r norm p) s D) :
    quotientGap p r norm D := by
  intro V ne inv
  obtain ⟨E,lt,dim⟩ := h V ne inv
  rw [quotient_image] at dim
  exact ⟨E,lt,dim⟩

end CutOverlaps.Dictionary.Past.Quotient
