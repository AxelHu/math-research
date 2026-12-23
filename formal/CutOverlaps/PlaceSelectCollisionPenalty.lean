import CutOverlaps.PlaceSelectCollisionPrice

/-! One fixed number of slots per unit of target length. The
resulting error per newly occupied label is exactly (4 M)⁻ⁿ. -/
noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open DistinctPressure.PacketGain.Guarding
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets.Shield

variable {A : Type*} [Fintype A] [Nonempty A] {I V U W Ω Δ K : Set ℂ} {φ : A → ℂ → ℂ}
    {o : ℂ} {f : List A}

open MobiusOverlaps.Cuts DistinctPressure DistinctPressure.Pressure
open scoped Pointwise

local notation "run" => RealMultipliers.word φ
open CollisionSum
variable {n m d l t u M : ℕ}
omit [Fintype A] [Nonempty A]

def slack (M n : ℕ) := (((4:ℝ)*M)^n)⁻¹

theorem slack_nonneg (M n : ℕ) : 0 ≤ slack M n := by unfold slack; positivity

variable {r : Context φ I} (z : r.Reserve) {b : ℕ}

def Enough (M b : ℕ) : Prop :=
  0 < b ∧ ((M:ℝ)*(4*M))*z.factor^b ≤ min 1 (Real.log 2/2)

theorem enough (M : ℕ) : ∃ b, Enough z M b := by
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one z.positive z.decay).const_mul
    ((M:ℝ)*(4*M))
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have less : (M:ℝ)*(4*M)*0 < min 1 (Real.log 2/2) := by
    rw [mul_zero]
    exact lt_min zero_lt_one (half_pos hl)
  obtain ⟨b,pos,small⟩ := ((eventually_gt_atTop 0).and (lim.eventually (gt_mem_nhds less))).exists
  exact ⟨b,pos,small.le⟩

theorem charge_small {Y : Type*} [Fintype Y] [Nonempty Y] (live : 1 ≤ M)
    (long : Enough z M b) (hn : 0 < n) (slots : b*n ≤ l)
    (card : Fintype.card Y ≤ M^n) :
    penalty Y (2*z.factor^l) ≤ slack M n := by
  have pos : 0 < (M:ℝ) := Nat.cast_pos.mpr live
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have nn : 0 ≤ 2*z.factor^l := mul_nonneg (by norm_num) (pow_nonneg z.positive _)
  have bound := long.2
  have base : 0 ≤ (M:ℝ)*(4*M)*z.factor^b := mul_nonneg (by positivity) (pow_nonneg z.positive _)
  have small := (pow_le_pow_of_le_one base (bound.trans (min_le_left _ _)) hn)
  rw [pow_one] at small
  have exp : ((M:ℝ)*(4*M)*z.factor^b)^n ≤ Real.log 2/2 :=
    small.trans (bound.trans (min_le_right _ _))
  have size : (Fintype.card Y:ℝ)-1 ≤ (M:ℝ)^n :=
    (sub_le_self _ zero_le_one).trans (by exact_mod_cast card)
  refine (penalty_le nn).trans ?_
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right size nn) hlog.le).trans ?_
  rw [slack,←one_div,div_le_div_iff₀ hlog (by positivity),one_mul]
  have cut := pow_le_pow_of_le_one z.positive z.decay.le slots
  calc
    _ ≤ (M:ℝ)^n * (2*z.factor^(b*n)) * (4*M)^n :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left cut (by norm_num)) (by positivity))
        (by positivity)
    _ = 2*((M:ℝ)*(4*M)*z.factor^b)^n := by rw [pow_mul,mul_pow,mul_pow]; ring
    _ ≤ _ := by linarith only [exp]

end CutOverlaps.History.Sets.Shield
