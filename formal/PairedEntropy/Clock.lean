import PairedEntropy.Plan

/-! The partial initial spatial block and the unused ends of the reversed angular window. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles Real
open scoped Classical

namespace PairedEntropy


/-- l = L−4 angular blocks are used. The epoch starts after the first m
spatial steps. Scale parameters n,b in all entropy statements are in nats. -/
structure Clock (l m : ℕ) (n b : ℝ) : Prop where
  step : 0 < b
  full : ((l:ℝ)+4)*(m*b) ≤ n
  floor : n < ((l:ℝ)+4)*(m*b) + ((l:ℝ)+4)*b

def duration (l m : ℕ) := (l+3)*m

theorem clock_bits (l n b : ℕ) (hb : 0 < b) :
    Clock l (n/((l+4)*b)) (n*log 2) (b*log 2) := by
  let m := n/((l+4)*b)
  have hl : 0 < log 2 := log_pos (by norm_num)
  have h₁ := Nat.div_mul_le_self n ((l+4)*b)
  have h₂ := Nat.mod_add_div n ((l+4)*b)
  have h₃ := Nat.mod_lt n (show 0 < (l+4)*b by positivity)
  have h₄ : ((l:ℝ)+4)*b*m ≤ n := by
    exact_mod_cast (show (l+4)*b*m ≤ n by rw [mul_comm _ m]; exact h₁)
  have h₅ : (n:ℝ) < ((l:ℝ)+4)*b*m + ((l:ℝ)+4)*b := by
    exact_mod_cast (show n < (l+4)*b*m+(l+4)*b by unfold m;omega)
  refine ⟨by positivity,?_,?_⟩
  · change ((l:ℝ)+4)*(m*(b*log 2)) ≤ n*log 2
    linarith only [mul_le_mul_of_nonneg_right h₄ hl.le]
  · change (n:ℝ)*log 2 < ((l:ℝ)+4)*(m*(b*log 2)) + ((l:ℝ)+4)*(b*log 2)
    linarith only [mul_lt_mul_of_pos_right h₅ hl]

variable {l m : ℕ} {n b : ℝ}

/-- The manuscript depth identity, in units of b. -/
theorem reverse_location {v : ℕ × ℕ} (hv : v ∈ visits l m) :
    m + (Plan.reversed l m).atStep v + ((v.1+2)*m + v.2) = (l+4)*m := by
  obtain ⟨hi,hj⟩ := visit.mp hv
  have h := slot_lt hi hj
  simp only [Plan.reversed,add_mul,one_mul]
  omega

namespace Clock

variable (U : Clock l m n b)

include U

theorem length : (duration l m:ℝ)*b ≤ n := by
  unfold duration
  push_cast
  linarith only [U.full,mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) U.step.le]

theorem twice (hn : ((l:ℝ)+4)*b ≤ n/2) : n ≤ (2*((l:ℝ)+4))*(m*b) := by
  linarith only [U.floor,hn]

theorem lost {d η : ℝ} (hd : d ≤ η*((l:ℝ)+4)) (he : 0 ≤ η) :
    ((duration l m:ℝ) - ↑(l*m:ℕ))*(d*b) ≤ 3*η*n := by
  unfold duration
  push_cast
  linarith only [mul_le_mul_of_nonneg_left U.full he,
    mul_le_mul_of_nonneg_right hd (mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) U.step.le)]

end Clock
end PairedEntropy
