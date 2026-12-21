import CutOverlaps.QuotientLiteral

/-! All sufficiently long blocks with a single comparison speed
for each lower tier. The last result assumes strict gaps only at
nonzero proper invariant subspaces plus the ambient inequality. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical RealInnerProductSpace Function
namespace CutOverlaps.Dictionary.Past.Quotient
open Transfer Packet Components Phase Dynamic
variable {A K : Type*} [Fintype K] [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (p : Process A)
    {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)


theorem all_lengths (hp : p.Positive) {D : ℝ} (hd : 1 ≤ D)
    (dim : Ball.Exact (Natural.image r norm p) D)
    (gap : imageGap (Natural.image r norm p) s D) :
    ∃ B q : ℝ, (D-1) * Natural.chi p s < B ∧ 0 < q ∧
    ∀ γ : ℝ, lowerTier ((D-1) * Natural.chi p s) γ →
      ∃ τ : ℝ, 0 < τ ∧ τ < Natural.chi p s ∧ γ < B ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ a : ℕ in atTop,
        twoTails p γ B q ε (credit (a := a) p r norm (depthAt τ a) γ B) ∧
        fits s c (depthAt τ a) (centredPrice p r norm a (depthAt τ a) γ B) := by
  obtain ⟨T,q,gt,pq,mass⟩ := upper_outliers p r norm hp dim gap
  have pos := positive_clock p r
  obtain ⟨B,more,room⟩ := exists_between (mul_lt_mul_of_pos_right gt pos)
  refine ⟨B,q/2,more,half_pos pq,?_⟩
  intro γ tier
  obtain ⟨τ,t,pt,slow,upper,caseT,rates⟩ :=
    compare_depths pos (sub_nonneg.mpr hd) gt tier more room
  refine ⟨τ,pt,slow,upper,?_⟩
  intro ε pe
  have low := lower_outliers p r norm dim caseT (half_pos pe)
  have clock := (late_rare p r slow).eventually_lt_const (lt_min (half_pos pe) (half_pos pq))
  filter_upwards [rates,clock,(depth_large pt).eventually (low.and mass)] with a depths time law
  exact ⟨centred_tails p r norm tier.1 upper depths.1 depths.2 time.le law.1 law.2,
    centred_fits p r norm hp _ _ _ _⟩

theorem centred_prices (hp : p.Positive) {D : ℝ} (hd : 1 ≤ D)
    (dim : Ball.Exact (Natural.image r norm p) D)
    (gap : imageGap (Natural.image r norm p) s D) :
    twoPrices p s c ((D-1) * Natural.chi p s) := by
  obtain ⟨B,q,more,pq,use⟩ := all_lengths p r norm hp hd dim gap
  refine ⟨B,q,more,pq,?_⟩
  intro γ tier ε pe
  obtain ⟨τ,_,_,_,run⟩ := use γ tier
  refine ⟨2,by norm_num,?_⟩
  intro N
  obtain ⟨a,ha,tails,fit⟩ := ((eventually_ge_atTop N).and (run ε pe)).exists
  exact ⟨a,ha,depthAt τ a,credit p r norm (depthAt τ a) γ B,tails,fit⟩

theorem image_projected (hp : p.Positive) {D : ℝ} (hd : 1 ≤ D)
    (dim : Ball.Exact (Natural.image r norm p) D)
    (gap : imageGap (Natural.image r norm p) s D) :
    ∃ w : ℝ, D-1 < w ∧ projectedTail p r norm w :=
  twoPrices.projected r norm p (sub_nonneg.mpr hd) (centred_prices p r norm hp hd dim gap)

open StationaryCut Layout

theorem image_result [Nonempty K] (hp : p.Positive) {D : ℝ}
    (dim : Ball.Exact (Natural.image r norm p) D)
    (zero : rateOf s p ≤ 0)
    (gap : 1 ≤ D → imageGap (Natural.image r norm p) s D) :
    (∃ δ : ℝ, 0 < δ ∧ SmallProjection hp r c δ) ∧ AbsoluteRare hp r c :=
  twoPrices.result r norm p hp (dimension_nonnegative p r norm dim) dim zero
    fun h => centred_prices p r norm hp h dim (gap h)

theorem proper_result [Nonempty K] (hp : p.Positive) {D : ℝ}
    (dim : Ball.Exact (Natural.image r norm p) D)
    (zero : rateOf s p ≤ 0) (ambient : D < Fintype.card K)
    (gap : 1 ≤ D → properGap (Natural.image r norm p) s D) :
    (∃ δ : ℝ, 0 < δ ∧ SmallProjection hp r c δ) ∧ AbsoluteRare hp r c :=
  image_result p r norm hp dim zero fun h => (gap h).all ambient

end CutOverlaps.Dictionary.Past.Quotient
