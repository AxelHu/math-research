import CutOverlaps.ClockPacketDensity
import CutOverlaps.ClockPacketDraw

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

open Phase Components Pressure.Interval
variable {K : Set unitInterval} {A N : ℕ} {D ρ : ℝ}

theorem at_all_scales (D : ℝ) (A : ℕ) (pρ : 0 < ρ)
    (compact : IsCompact K) (live : K.Nonempty) (small : (dimH K).toReal < 1) :
    ∃ b : ℕ, ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop,
      ∀ q : Source K, Costs q D (2*ρ*n) (A*n) → Frequent q b n η := by
  let δ := (1 - (dimH K).toReal)/2
  have pd : 0 < δ := by unfold δ; linarith only [small]
  let θ := min (ρ/6) (δ*ρ/((A:ℝ)+7))
  have pt : 0 < θ := lt_min (by positivity) (by positivity)
  have tiny : 6*θ ≤ ρ := by
    rw [mul_comm]
    exact (le_div_iff₀ (by norm_num : (0:ℝ)<6)).mp (min_le_left _ _)
  have low : ((A:ℝ)+7)*θ ≤ δ*ρ := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : (0:ℝ)<A+7)).mp (min_le_right _ _)
  obtain ⟨m,hm⟩ := eventually_atTop.1 (regime_eventually D A pt tiny)
  obtain ⟨r,hr⟩ := exists_nat_gt (1/ρ)
  let l := max m r
  have enough : 1 ≤ l*ρ := (div_le_iff₀ pρ).mp (hr.le.trans
    (Nat.cast_le.mpr (le_max_right m r)))
  refine ⟨l*A,δ * Real.log 2 / 8,by have := log_two_pos; positivity,?_⟩
  filter_upwards [hm l (le_max_left _ _),frequent pd] with n reg tests
  intro q p
  have w := p.wide reg.1
  have lo : n ≤ l*width q := by
    have h := (mul_le_mul_of_nonneg_right enough (Nat.cast_nonneg (α := ℝ) n)).trans
      ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left w.1 (Nat.cast_nonneg _)))
    rw [one_mul] at h
    exact_mod_cast h
  have hi : l*width q ≤ l*A*n := (Nat.mul_le_mul_left _ w.2).trans_eq (Nat.mul_assoc _ _ _).symm
  exact tests q _ _ lo hi
    (p.window reg.1 compact live (by unfold δ; linarith) pd.le low reg.2)

variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}

def rate (G : Generators σ) := -Pressure.bits G.hi / 2

def scaleCap (G : Generators σ) (N : ℕ) := ⌈(N:ℝ)*(-Pressure.bits G.lo)⌉₊ + 1

theorem rate_pos (G : Generators σ) : 0 < rate G := by
  unfold rate
  exact div_pos (neg_pos.mpr G.family.system.bits_hi_neg) (by norm_num)

theorem Prepared.costs {q : Source K} {f g : σ} {n s h : ℕ}
    (p : Prepared G q f g N n s h) (R : Distortion.Data G.map Line.segment) :
    Costs q (Pressure.bits R.maximum) (2*rate G*n) ((scaleCap G N:ℝ)*n) := by
  obtain ⟨r,_,le,_⟩ := p
  have high : (N:ℝ)*(-Pressure.bits G.lo) ≤ scaleCap G N :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  have z := mul_le_mul_of_nonneg_right high (Nat.cast_nonneg (α := ℝ) n)
  have c := Clock.costs r R (u := n) (v := (N:ℝ)*n) (fun a => by exact_mod_cast le a)
  constructor
  · intro a
    have y := c.bounded a
    unfold rate
    exact ⟨by linarith only [y.1],by linarith only [y.2,z]⟩
  · exact c.distortion

end DistinctPressure.PacketGain.Clock
