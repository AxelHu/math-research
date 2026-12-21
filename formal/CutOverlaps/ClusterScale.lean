import CutOverlaps.Remote
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-! The actual dyadic schedule. All levels, including i = 0,
satisfy the total accuracy bound for the initial report. -/

noncomputable section
open Filter Topology
namespace CutOverlaps.Components

def tolerance (t : ℝ) := (2:ℝ)^(-t)

def magnitude (N : ℕ) := (2:ℝ)^N

def scale (c n i : ℕ) := magnitude (width c n i)

theorem tolerance_pos (t : ℝ) : 0 < tolerance t := Real.rpow_pos_of_pos (by norm_num) _

theorem tolerance_anti : Antitone tolerance :=
  fun _ _ h => Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg h)

theorem tolerance_nat (i : ℕ) : tolerance i = (1/2:ℝ)^i := by
  rw [tolerance,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast,one_div,inv_pow]

theorem tolerance_cost (m : ℕ) (t : ℝ) :
    (2:ℝ)^m * tolerance t = tolerance (t-m) := by
  unfold tolerance
  rw [←Real.rpow_natCast,←Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  congr 1
  ring

theorem twice (N : ℕ) : 2*(N:ℝ) ≤ magnitude N := by
  cases N with
  | zero => simp [magnitude]
  | succ N =>
    rw [magnitude,pow_succ,mul_comm ((2:ℝ)^N)]
    have b : ((N+1:ℕ):ℝ) ≤ 2^N := by exact_mod_cast N.lt_two_pow_self
    exact mul_le_mul_of_nonneg_left b (by norm_num)

theorem magnitude_mono : Monotone magnitude :=
  fun _ _ h => pow_le_pow_right₀ (by norm_num) h

theorem width_ge {c n : ℕ} (hc : 0 < c) (hn : 0 < n) (i : ℕ) : 2^i ≤ width c n i :=
  le_mul_of_one_le_left (Nat.zero_le _) (Nat.mul_pos hc hn)

theorem index_le_half {c n : ℕ} (hc : 0 < c) (hn : 0 < n) (i : ℕ) :
    (i:ℝ) ≤ scale c n i / 2 := by
  have a : (i:ℝ) ≤ width c n i := by
    exact_mod_cast i.lt_two_pow_self.le.trans (width_ge hc hn i)
  unfold scale
  linarith only [a,twice (width c n i)]

theorem scale_step (c n i : ℕ) : scale c n (i+1) = scale c n i ^ 2 := by
  unfold scale magnitude width
  rw [pow_succ (2:ℕ) i,←mul_assoc,←pow_mul]

theorem scale_mono (c n : ℕ) : Monotone (scale c n) := by
  intro i j h
  exact magnitude_mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h))

theorem scale_limit {c n : ℕ} (hc : 0 < c) (hn : 0 < n) :
    Tendsto (fun i => tolerance (scale c n i)) atTop (𝓝 0) := by
  apply squeeze_zero (fun i => (tolerance_pos _).le) _
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  intro i
  rw [←tolerance_nat]
  exact tolerance_anti (by linarith only [index_le_half hc hn i,Nat.cast_nonneg (α := ℝ) i])

theorem total_accuracy {c n : ℕ} (hc : 0 < c) (hn : 0 < n) (i : ℕ) :
    ((2^i:ℕ):ℝ) * tolerance (scale c n i) ≤ tolerance (scale c n i / 2) := by
  rw [Nat.cast_pow,Nat.cast_ofNat,tolerance_cost]
  exact tolerance_anti (by linarith only [index_le_half hc hn i])

end CutOverlaps.Components
