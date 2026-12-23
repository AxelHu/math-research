import CutOverlaps.ClockPacketDiscount

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

open Components Phase Pressure Pressure.Interval History.Cylinder
open scoped Classical

variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {K : Set unitInterval} {q : Source K} {r : Original G q}
    {f g : σ} {s h m d : ℕ} {x y : ℝ}

variable {R U A C N J H a b c : ℕ} {B η θ ρ τ : ℝ}

open Topology

theorem period_small {u : ℝ} (pos : 0 < u) : ∀ᶠ i : ℕ in atTop, period i ≤ u := by
  have t : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  filter_upwards [t.eventually_lt_const pos] with i hi
  rw [period,tolerance_nat]
  exact hi.le

theorem tune (large : 1 ≤ B) (pη : 0 < η) (pt : 0 < τ) (C d : ℕ) :
    ∃ a b c : ℕ, 1 ≤ b+a ∧ Settings B (period c) η (period b) c ∧
      B*period (b+a) ≤ period c/8 ∧ ((C:ℝ)+2)*((a+2)*d+1) ≤ τ/4*(b+a) := by
  have bill := bill_pos large
  have pos := zero_lt_one.trans_le large
  obtain ⟨j,small⟩ := (period_small (by positivity : 0 < η/(4*Clock.bill B))).exists
  obtain ⟨a,sa⟩ := (period_small (div_pos (period_pos j)
    (by positivity : (0:ℝ)<8*B))).exists
  obtain ⟨b,big⟩ := exists_nat_gt ((((C:ℝ)+2)*(((a:ℝ)+2)*d+1))/(τ/4))
  refine ⟨a,b+1,b+1+j,by omega,⟨large,period_pos _,?_,le_rfl,pη,?_⟩,?_,?_⟩
  · rw [period,tolerance_nat]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  · rw [error,split_period]
    have hi := (le_div_iff₀ (by positivity : 0 < 4*Clock.bill B)).mp small
    linarith only [mul_le_mul_of_nonneg_left hi (period_pos (b+1)).le]
  · rw [split_period,split_period (b+1) j]
    have hi := (le_div_iff₀ (by positivity : 0 < 8*B)).mp sa
    linarith only [mul_le_mul_of_nonneg_left hi (period_pos (b+1)).le]
  have k := (div_lt_iff₀ (by positivity : 0 < τ/4)).mp big
  rw [Nat.cast_succ]
  linarith only [k,pt,mul_nonneg pt.le (Nat.cast_nonneg (α := ℝ) a)]

theorem pick_small (pρ : 0 < ρ) (pt : 0 < τ) (A : ℕ) (L : ℝ) :
    ∃ θ : ℝ, 0 < θ ∧ 6*θ ≤ ρ ∧ ((A:ℝ)+6)*θ ≤ τ ∧ L*θ ≤ τ/2 := by
  let c := (A:ℝ)+6+|L|
  have h : 0 < c := by unfold c; positivity
  let θ := min (ρ/6) (τ/2/c)
  have t : 0 < θ := lt_min (by positivity) (by positivity)
  have s : θ*c ≤ τ/2 := (le_div_iff₀ h).mp (min_le_right _ _)
  refine ⟨θ,t,?_,?_,?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ (by norm_num : (0:ℝ)<6)).mp (min_le_left _ _)
  · unfold c at s
    linarith only [s,pt,mul_nonneg t.le (abs_nonneg L)]
  unfold c at s
  linarith only [s,mul_le_mul_of_nonneg_left (le_abs_self L) t.le,
    mul_nonneg t.le (Nat.cast_nonneg (α := ℝ) A),t]

end DistinctPressure.PacketGain.Clock
