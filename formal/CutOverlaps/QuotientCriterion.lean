import CutOverlaps.QuotientTiers

/-! Both projected ball estimates give the hypotheses of
the dynamic price theorem. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical RealInnerProductSpace Function
namespace CutOverlaps.Dictionary.Past.Quotient
open Transfer Packet Components Phase Dynamic
variable {A K : Type*} [Fintype K] [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (p : Process A)
    {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)

theorem two_prices (hp : p.Positive) {R : ℝ} (n : 0 ≤ R)
    (low : lower p r norm R) (high : higher p r norm R) :
    twoPrices p s c (R * Natural.chi p s) := by
  obtain ⟨T,q,gt,pq,mass⟩ := high
  have pos := positive_clock p r
  obtain ⟨B,more,room⟩ := exists_between (mul_lt_mul_of_pos_right gt pos)
  refine ⟨B,q/2,more,half_pos pq,?_⟩
  intro γ tier ε pe
  obtain ⟨τ,t,pt,slow,gap,caseT,rates⟩ := compare_depths pos n gt tier more room
  have lowerTk : ∀ᶠ k : ℕ in atTop, ∀ u, p.law.real (heavy p r norm u k t) ≤ ε/2 := by
    rcases caseT with less|zero
    · exact low t less (ε/2) (half_pos pe)
    filter_upwards with k u
    rw [no_heavy _ _ _ _ _ zero,measureReal_empty]
    exact (half_pos pe).le
  have good := (late_rare p r slow).eventually_lt_const
    (lt_min (half_pos pe) (half_pos pq))
  refine ⟨2,by norm_num,?_⟩
  intro N
  obtain ⟨a,ha,⟨floor,reward⟩,clock,l,h⟩ :=
    ((eventually_ge_atTop N).and (rates.and (good.and
      ((depth_large pt).eventually (lowerTk.and mass))))).exists
  exact ⟨a,ha,depthAt τ a,rebate p r norm (depthAt τ a) γ B,
    tails p r norm tier.1 gap floor reward clock.le l h, fits_rebate p r norm hp _ _ _ _⟩

open StationaryCut Layout
variable [Nonempty K] {α : ℝ}

theorem from_balls (hp : p.Positive) (ha : 0 ≤ α)
    (exactDim : Ball.Exact (Natural.image r norm p) α) (zero : rateOf s p ≤ 0)
    (input : 1 ≤ α → lower p r norm (α-1) ∧ higher p r norm (α-1)) :
    (∃ δ : ℝ, 0 < δ ∧ SmallProjection hp r c δ) ∧ AbsoluteRare hp r c :=
  twoPrices.result r norm p hp ha exactDim zero fun h =>
    two_prices p r norm hp (sub_nonneg.mpr h) (input h).1 (input h).2

end CutOverlaps.Dictionary.Past.Quotient
