import CutOverlaps.PastScalar

/-! Final entrances for the actual bills and the actual
absolute rarity predicate. A nontrivial angular input is needed
only at or above dimension one. In the signed scalar case only
fixed quotient dimensions, with separate strict gaps, remain. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.Past
open Transfer Cells Packet
open Filter StationaryCut Layout
variable {A K : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [Fintype K] {p : Process A} (hp : p.Positive)
    {s : A → RatioMark K} {c : A → Space K} (r : ClockRange s) (norm : Layout.normalized s c)

variable [Nonempty K] {α w : ℝ} (ha : 0 ≤ α) (exactDim : Ball.Exact (Natural.image r norm p) α)
include ha exactDim

theorem projected_result (zero : rateOf s p ≤ 0) (gap : α-1 < w)
    (input : projectedTail p r norm w) :
    (∃ δ : ℝ, 0 < δ ∧ SmallProjection hp r c δ) ∧ AbsoluteRare hp r c := by
  let δ := (w-(α-1))/2
  have d : 0 < δ := half_pos (sub_pos.mpr gap)
  have h := projectedTail.projection hp r norm ha exactDim zero d.le
    (show α-1+2*δ ≤ w by unfold δ; linarith only) input
  exact ⟨⟨δ,d,h⟩,SmallProjection.absolute hp r c norm d h⟩

theorem finite_charts (zero : rateOf s p ≤ 0) (gap : α-1 < w)
    {I : Type*} [Finite I] (F : I → Chart A)
    (ok : ∀ i, viable p s w (F i))
    (cover : ∀ u : Space K, ‖u‖ = 1 → ∃ i, permits s c (F i).d (F i).price u) :
    (∃ δ : ℝ, 0 < δ ∧ SmallProjection hp r c δ) ∧ AbsoluteRare hp r c :=
  projected_result hp r norm ha exactDim zero gap (chart_tail p r norm F ok cover)

theorem invariant_result (zero : rateOf s p ≤ 0)
    (inv : ∀ u : Space K, ‖u‖ = 1 → invariantLine s u)
    (gap : 1 ≤ α → ∀ u : Space K, ‖u‖ = 1 → ∃ D : ℝ, α-1 < D ∧
      Ball.Exact (p.law.map (sight r norm u)) D) :
    (∃ δ : ℝ, 0 < δ ∧ SmallProjection hp r c δ) ∧ AbsoluteRare hp r c := by
  rcases lt_or_ge α 1 with low|high
  · exact projected_result hp r norm ha exactDim zero (sub_neg.mpr low)
      (projectedTail.of_nonpositive p r norm le_rfl)
  obtain ⟨w,gt,h⟩ := invariant_tail p r norm hp high inv (gap high)
  exact projected_result hp r norm ha exactDim zero gt h

omit exactDim in
theorem signed_result (contract : ∀ a, (s a).ratio < 1)
    (t : A → ℝ) (scalar : ∀ a x, (s a).act x = t a • x)
    (dim : Ball.Exact (Natural.image (ClockRange.make s contract) norm p) α)
    (gap : 1 ≤ α → ∀ u : Space K, ‖u‖ = 1 → ∃ D : ℝ, α-1 < D ∧
      Ball.Exact (p.law.map (sight (ClockRange.make s contract) norm u)) D) :
    (∃ δ : ℝ, 0 < δ ∧ SmallProjection hp (ClockRange.make s contract) c δ) ∧
      AbsoluteRare hp (ClockRange.make s contract) c :=
  invariant_result hp _ norm ha dim (scalar_rate p (t := t) scalar)
    (fun u _ => scalar_invariant (t := t) scalar u) gap

end CutOverlaps.Dictionary.Past
