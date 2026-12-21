import CutOverlaps.QuotientClosed

/-! Statements (1) and (2) directly for the self-similar law.
The improvement and its probability precede the radius multiple.
The depth threshold is independent of the unit normal. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical RealInnerProductSpace Function
namespace CutOverlaps.Dictionary.Past.Quotient
open Transfer Packet Components Phase Dynamic
variable {A K : Type*} [Fintype K] [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (p : Process A)
    {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)


theorem image_real {S : Set (Space K)} (m : MeasurableSet S) :
    (Natural.image r norm p).real S = p.law.real (Natural.code r norm ⁻¹' S) := by
  rw [measureReal_def,Natural.image,Measure.map_apply (Natural.measurable r norm) m]
  rfl

theorem high_mass_bound (hp : p.Positive) {D : ℝ}
    (dim : Ball.Exact (Natural.image r norm p) D) (gap : quotientGap p r norm D) :
    ∃ γ q : ℝ, 0 < γ ∧ 0 < q ∧ ∀ H : ℝ, 0 < H → ∀ᶠ k : ℕ in atTop, ∀ u : Axis K,
      q ≤ (Natural.image r norm p).real
        {x | massAt (Natural.image r norm p) (project u.val) k H x ≤
          tolerance ((D-1+γ)*k)} := by
  obtain ⟨t,q,gt,pq,run⟩ := uniform_higher p r norm hp dim gap
  obtain ⟨b,gb,bt⟩ := exists_between gt
  refine ⟨b-(D-1),q,sub_pos.mpr gb,pq,?_⟩
  intro H _
  obtain ⟨j,away⟩ := shifted p r norm bt H
  simp only [show D-1+(b-(D-1)) = b by ring]
  apply after_offset j
  filter_upwards [run,away] with k hk inc u
  rw [image_real p r norm (measurableSet_le
    (measurable_mass _ _ (meas_axis u) _ _) measurable_const)]
  apply (hk u).trans
  refine measureReal_mono ?_
  intro x hx
  change massAt (Natural.image r norm p) (project u.val) (k+j) H (Natural.code r norm x)
    ≤ tolerance (b*↑(k+j:ℕ))
  exact le_of_not_gt (fun h => hx (inc u h))

theorem low_tail (D : ℝ) (dim : Ball.Exact (Natural.image r norm p) D)
    {η H : ℝ} (pos : 0 < η) (_ : 0 < H) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ u : Axis K,
      (Natural.image r norm p).real
        (centres (Natural.image r norm p) (project u.val) k H (D-1-η)) ≤ ε := by
  intro ε pe
  obtain ⟨t,bt,lt⟩ := exists_between (sub_lt_self (D-1) pos)
  obtain ⟨j,away⟩ := shifted p r norm bt H
  apply after_offset j
  filter_upwards [uniform_lower p r norm dim _ lt _ pe,away] with k hk inc u
  rw [image_real p r norm (measurable_centres _ _ (meas_axis u) _ _ _)]
  exact (measureReal_mono (inc u)).trans (hk u)

end CutOverlaps.Dictionary.Past.Quotient
