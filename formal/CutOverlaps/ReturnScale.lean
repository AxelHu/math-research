import CutOverlaps.ClusterGap
import CutOverlaps.Schedule

/-! The bound Bᵈ ≤ t^(1/4) with the exact logarithmic condition
on the spacing constant. In the final endpoint estimate both
inverse losses fit within the same exponent budget. -/

noncomputable section
namespace CutOverlaps.Components

def Covers (B : ℝ) (K c : ℕ) := 4 * ((K:ℝ)+1) * Real.log B ≤ c * Real.log 2

theorem cover_exists (B : ℝ) (K : ℕ) :
    ∃ c : ℕ, K+1 ≤ c ∧ Covers B K c := by
  obtain ⟨j,h⟩ := exists_nat_gt (4 * ((K:ℝ)+1) * Real.log B / Real.log 2)
  refine ⟨max (K+1) j,le_max_left _ _,?_⟩
  unfold Covers
  rw [←div_le_iff₀ log_two_pos]
  exact h.le.trans (Nat.cast_le.mpr (le_max_right _ _))

variable {B : ℝ} {K c n i d N : ℕ}

theorem Covers.power (covers : Covers B K c) (base : 1 ≤ B)
    (len : d ≤ spanLength n ((K+1)*n) (2^i)) :
    B^d ≤ scale c n i ^ (1/4:ℝ) := by
  have pos : 0 < B := zero_lt_one.trans_le base
  have lim : d ≤ (K+1)*n*2^i := len.trans
    (schedule_length (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) le_rfl i)
  have h := mul_le_mul_of_nonneg_right covers
    (show 0 ≤ (n:ℝ)*2^i by positivity)
  have e := mul_le_mul_of_nonneg_right
    (Nat.cast_le (α := ℝ) |>.mpr lim) (Real.log_nonneg base)
  push_cast at e
  unfold scale magnitude
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_rpow (by positivity),Real.log_pow,Real.log_pow,width]
  push_cast
  linarith only [h,e]

theorem quarter_large (big : 8 ≤ N) : 4 ≤ magnitude N ^ (1/4:ℝ) := by
  have e : magnitude 8 ^ (1/4:ℝ) = 4 := by
    rw [magnitude,←Real.rpow_natCast,←Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
      show ((8:ℕ):ℝ) * (1/4) = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    norm_num
  exact e.ge.trans (Real.rpow_le_rpow (by unfold magnitude; positivity)
    (magnitude_mono big) (by norm_num))

theorem return_budget {t v : ℝ} (p : 1 ≤ t) (large : 4 ≤ t ^ (1/4:ℝ))
    (bound : v ≤ t ^ (1/4:ℝ)) :
    t^2 + 2*v*t^3 ≤ t ^ (7/2:ℝ) := by
  have z : 0 < t := zero_lt_one.trans_le p
  have e : 1 + 2*v ≤ (t ^ (1/4:ℝ))^2 := by
    nlinarith only [large,bound]
  have s : t^2 ≤ t^3 := pow_le_pow_right₀ p (by decide)
  calc
    _ ≤ (1+2*v)*t^3 := by rw [add_mul,one_mul]; exact add_le_add s le_rfl
    _ ≤ (t ^ (1/4:ℝ))^2 * t^3 := mul_le_mul_of_nonneg_right e (by positivity)
    _ = t ^ (7/2:ℝ) := by
      rw [←Real.rpow_natCast _ 2,←Real.rpow_mul z.le,←Real.rpow_natCast t 3,
        ←Real.rpow_add z]
      norm_num

theorem power_budget {D b : ℕ} (hd : D ≤ N) (hb : b ≤ N) (big : 8 ≤ N)
    (bound : B^d ≤ magnitude N ^ (1/4:ℝ)) :
    ((D*b:ℕ):ℝ) + 2 * B^d * magnitude N ^ 3 ≤ magnitude N ^ (7/2:ℝ) :=
  (add_le_add (count_cost hd hb) le_rfl).trans
    (return_budget (one_le_pow₀ (by norm_num)) (quarter_large big) bound)

end CutOverlaps.Components
