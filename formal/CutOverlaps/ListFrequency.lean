import CutOverlaps.ListMoment

/-! The length parameter is the horizon, even if the output
alphabet changes on each horizon. -/

noncomputable section
open Set MeasureTheory Filter
open scoped Classical
namespace CutOverlaps

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : ℕ → Cells Ω} {B : ℕ → Set Ω} {M : ℕ} {b : ℝ}

theorem Moment.fixed {F : ℕ → Ω → ℝ} {C : ℝ} (hb : 0 < b)
    (h : ∀ n, Moment μ (F n) C) :
    ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, F n x ≤ n*b := by
  obtain ⟨r,one,high⟩ := exists_between (Real.one_lt_exp_iff.mpr (mul_pos hb log_two_pos))
  apply Moment.eventual (zero_le_one.trans one.le) high
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt one).eventually
    (eventually_ge_atTop C)] with n nn
  obtain ⟨u,it,cost,le⟩ := h n
  exact ⟨u,it,cost.trans nn,le⟩

theorem Cells.rows_eventual (rows : ∀ n, (X n).ShortRows (Y n) (B n) M)
    (pos : 0 < M) (live : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∈ B n) (hb : 0 < b) :
    ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, Cells.score μ univ (X n) (Y n) x ≤ n*b := by
  filter_upwards [live,Moment.fixed hb (fun n => (rows n).moment (μ := μ) pos)] with x hx he
  filter_upwards [hx,he] with n hn bound
  have hit : ((Y n).atPoint x ∩ B n).Nonempty := ⟨x,(Y n).mem x,hn⟩
  simpa only [Cells.fallback,if_pos hit,sub_zero] using bound

end CutOverlaps
