import CutOverlaps.PastProjected

/-! Actual projection error and sparse bad rows. A fixed gap in
the one-copy marginal information tails, uniform in the choice of
a deterministic direction, suffices. In dimension below one the
directional condition disappears. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.Past
open Transfer Cells Packet
open Filter StationaryCut Layout
variable {A K : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [Fintype K] {p : Process A} (hp : p.Positive)
    {s : A → RatioMark K} {c : A → Space K} (r : ClockRange s) (norm : Layout.normalized s c)

variable {α δ w : ℝ} (ha : 0 ≤ α) (exactDim : Ball.Exact (Natural.image r norm p) α)
    (zero : rateOf s p ≤ 0)
include ha exactDim zero

theorem profile.projection (hd : 0 ≤ δ) (input : profile p r norm α δ) :
    SmallProjection hp r c δ :=
  TrueShortfall.projection hp r c norm ha exactDim zero hd
    (finiteProfile.trueShortfall hp r c norm ha hd (profile.finite p r norm input))

theorem profile.absolute [Nonempty K] (hd : 0 < δ) (input : profile p r norm α δ) :
    AbsoluteRare hp r c :=
  finiteProfile.absolute hp r c norm ha exactDim zero hd (profile.finite p r norm input)

theorem projectedTail.projection (hd : 0 ≤ δ) (slack : α-1+2*δ ≤ w)
    (input : projectedTail p r norm w) : SmallProjection hp r c δ :=
  profile.projection hp r norm ha exactDim zero hd
    (lowerTail.profile p r norm ha hd (projectedTail.lowerTail p r norm exactDim slack input))

theorem projectedTail.absolute [Nonempty K] (gap : α-1 < w)
    (input : projectedTail p r norm w) : AbsoluteRare hp r c := by
  let δ := (w-(α-1))/2
  have pos : 0 < δ := half_pos (sub_pos.mpr gap)
  exact SmallProjection.absolute hp r c norm pos
    (projectedTail.projection hp r norm ha exactDim zero pos.le
      (by unfold δ; linarith only) input)

theorem subcritical_projection (gap : α < 1) :
    SmallProjection hp r c ((1-α)/2) :=
  projectedTail.projection hp r norm ha exactDim zero (half_pos (sub_pos.mpr gap)).le
    (show α-1 + 2*((1-α)/2) ≤ 0 by linarith only) (projectedTail.of_nonpositive p r norm le_rfl)

theorem subcritical_absolute [Nonempty K] (gap : α < 1) : AbsoluteRare hp r c :=
  SmallProjection.absolute hp r c norm (half_pos (sub_pos.mpr gap))
    (subcritical_projection hp r norm ha exactDim zero gap)

end CutOverlaps.Dictionary.Past
