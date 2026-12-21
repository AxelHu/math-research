import CutOverlaps.ScheduleAllocation

/-! A fixed positive directional gap and small canonical row errors
suffice for rarity. No upper estimate on the single-copy gain is an
input. The threshold is simultaneous for all tables and all M. -/
noncomputable section
open MeasureTheory Finset Filter MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary
open Transfer Layout Lags

variable {A K : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [Nonempty A] [Fintype K] {p : Process A} (hp : p.Positive)
    {s : A → RatioMark K} (r : ClockRange s) (c : A → Space K)

variable [Nonempty K] {δ : ℝ}

theorem SmallProjection.pointwise (norm : normalized s c) (margin : 0 < δ)
    (localCost : SmallProjection hp r c δ) {η : ℝ} (pos : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, ∀ pm : 0 < m, ∀ u : Draws.Space n m,
      absoluteCount hp r c η pm u ≤ η*(m*(n:ℝ)) := by
  let C := 8*leading r p+1
  let τ := η/(Frames.shifts K * Frames.feeFactor)
  have hs : 0 < Frames.shifts K := by unfold Frames.shifts; positivity
  have ht : 0 < τ := div_pos pos (mul_pos hs Frames.feeFactor_pos)
  have settle : Frames.shifts K*(Frames.feeFactor*τ) = η := by
    rw [←mul_assoc]
    exact mul_div_cancel₀ η (mul_pos hs Frames.feeFactor_pos).ne'
  let γ := δ*τ/2
  have hg : 0 < γ := half_pos (mul_pos margin ht)
  obtain ⟨k₀,ready⟩ := eventually_atTop.1 (localCost γ hg)
  obtain ⟨b,big,gap,threshold,fit⟩ :=
    Frames.Pace.tune (Fintype.card K) (timeFactor r) C pos margin ht k₀
  have span : 0 < b.span := Nat.add_pos_left (Nat.mul_pos b.blocks b.step) _
  filter_upwards [ready b.k big b rfl gap,
    gain_invoice hp r c norm span zero_lt_one,
    schedule_buffer b.span ht,schedule_excess hp span ht,eventually_gt_atTop 0]
    with n pr gn bound corr pn m pm u
  have paid := schedule_count hp r c b fit pn pm u (bound m pm) (corr m pm u)
    (pr m pm u) (fun θ => gn m pm u θ b rfl)
  rwa [threshold,settle] at paid

theorem SmallProjection.absolute (norm : normalized s c) (margin : 0 < δ)
    (localCost : SmallProjection hp r c δ) : AbsoluteRare hp r c := by
  intro b hb η pos _ k
  obtain ⟨n₀,good⟩ := eventually_atTop.1
    (SmallProjection.pointwise hp r c norm margin localCost pos)
  let t := max (max k n₀) 1
  have tk : k ≤ t := (le_max_left _ _).trans (le_max_left _ _)
  have tn : n₀ ≤ t := (le_max_right _ _).trans (le_max_left _ _)
  have pn : 0 < t*b := Nat.mul_pos (show 1 ≤ t from le_max_right _ _) hb
  have large := good (t*b) (tn.trans (Nat.le_mul_of_pos_right t hb))
  refine ⟨t,tk,pn,?_⟩
  intro M
  let m := max M 1
  have pm : 0 < m := show 1 ≤ max M 1 from le_max_right _ _
  refine ⟨m,le_max_left _ _,pm,?_⟩
  let q := Draws.plan pn m
  conv_rhs => rw [←Average.constant q (η*Series.volume t b m)]
  exact sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (large m pm u) (q.nn u)

end CutOverlaps.Dictionary
