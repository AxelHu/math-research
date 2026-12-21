import CutOverlaps.QuotientPrice

/-! A deterministic comparison depth slightly slower than the
mean clock simultaneously serves both thresholds. The event
of falling short depends on the source only. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical RealInnerProductSpace Function
namespace CutOverlaps.Dictionary.Past.Quotient
open Transfer Packet Components Phase Dynamic
open Topology

theorem depth_large {τ : ℝ} (pos : 0 < τ) : Tendsto (depthAt τ) atTop atTop := by
  refine tendsto_atTop.2 fun j => ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((j:ℝ)/τ))] with a ha
  exact Nat.le_floor (((div_le_iff₀ pos).mp ha).trans_eq (mul_comm _ _))

theorem compare_depths {χ R T γ B : ℝ}
    (pos : 0 < χ) (nonneg : 0 ≤ R) (gap : R < T)
    (lo : lowerTier (R*χ) γ) (hi : R*χ < B) (room : B < T*χ) :
    ∃ τ t : ℝ, 0 < τ ∧ τ < χ ∧ γ < B ∧
      (t < R ∨ t ≤ 0) ∧
      ∀ᶠ a : ℕ in atTop, γ*a ≤ t*depthAt τ a ∧ B*a ≤ T*depthAt τ a := by
  have pt := nonneg.trans_lt gap
  have pb := (mul_nonneg nonneg pos.le).trans_lt hi
  have crit : B/T < χ := (div_lt_iff₀ pt).mpr (by rwa [mul_comm])
  have use (τ : ℝ) (h : B/T < τ) :
      ∀ᶠ a : ℕ in atTop, B*a ≤ T*depthAt τ a := by
    have pe := (div_pos pb pt).trans h
    have h' : B < T*τ := by rw [mul_comm]; exact (div_lt_iff₀ pt).mp h
    filter_upwards [((depth_rate pe).const_mul T).eventually_const_lt h',
      eventually_gt_atTop 0] with n hn pn
    rw [←mul_div_assoc] at hn
    exact ((lt_div_iff₀ (Nat.cast_pos.mpr pn)).mp hn).le
  rcases lo.2 with h|⟨_,zero⟩
  · obtain ⟨t,bt,rt⟩ := exists_between ((div_lt_iff₀ pos).mpr h)
    have tp := (div_nonneg lo.1 pos.le).trans_lt bt
    have e : γ/t < χ := by
      rw [div_lt_iff₀ tp,mul_comm]
      exact (div_lt_iff₀ pos).mp bt
    obtain ⟨τ,l,r⟩ := exists_between (max_lt crit e)
    obtain ⟨top,bot⟩ := max_lt_iff.mp l
    have pe := (div_pos pb pt).trans top
    refine ⟨τ,t,pe,r,h.trans hi,Or.inl rt,?_⟩
    have h' : γ < t*τ := by rw [mul_comm]; exact (div_lt_iff₀ tp).mp bot
    filter_upwards [((depth_rate pe).const_mul t).eventually_const_lt h',
      eventually_gt_atTop 0,use τ top] with n hn pn upper
    rw [←mul_div_assoc] at hn
    exact ⟨((lt_div_iff₀ (Nat.cast_pos.mpr pn)).mp hn).le,upper⟩
  obtain ⟨τ,l,r⟩ := exists_between crit
  refine ⟨τ,0,(div_pos pb pt).trans l,r,zero.trans_lt pb,Or.inr le_rfl,?_⟩
  filter_upwards [use τ l] with a h
  exact ⟨by simp [zero],h⟩

variable {A K : Type*} [Fintype K] [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (p : Process A)
    {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)

def late (s : A → RatioMark K) (a d : ℕ) := {x : Path A | Natural.L s a x < d}

omit [Nonempty A] in
theorem late_meas (s : A → RatioMark K) (a d : ℕ) : MeasurableSet (late s a d) := by
  apply Angles.cells_measurable (words A a)
  intro x hx y hy
  change block 0 a y = block 0 a x at hy
  unfold late Natural.L
  rw [Set.mem_setOf_eq,multiply_depends s _ hy]
  exact hx

include r in
omit [Nonempty A] in
theorem late_rare {τ : ℝ} (low : τ < Natural.chi p s) :
    Tendsto (fun a : ℕ => p.law.real (late s a (depthAt τ a))) atTop (𝓝 0) := by
  apply rare_events p.law (fun a => late_meas s a _)
  filter_upwards [Natural.clock_limit r p] with x hx
  filter_upwards [hx.eventually_const_lt low,eventually_gt_atTop 0] with a ha pa
  have e := (lt_div_iff₀ (show 0 < (a:ℝ) by exact_mod_cast pa)).mp ha
  exact not_lt.mpr (show depthAt τ a ≤ Natural.L s a x from Nat.floor_le_of_le e.le)

end CutOverlaps.Dictionary.Past.Quotient
