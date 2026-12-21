import PinnedProfiles.Micro
import PinnedProfiles.Rank

/-! Summing capacities over macro steps cancels the initial depth loss. -/

noncomputable section
open Finset SpreadProjections
open scoped Classical

namespace PinnedProfiles


/-- In log base two. The explicit D₀ cost of omitted depths cancels with the
reduced time Jb ≤ n−D₀. -/
def rankLoss (c m J : ℕ) (d κ e : ℝ) :=
  d*width c m + d*e + J*((c+2)*κ + 7*d*m)

def logProduct (n c m J : ℕ) (d κ v e : ℝ) :=
  (d-1-v)*n + rankLoss c m J d κ e

theorem rankLoss_nonneg {c m J : ℕ} {d κ e : ℝ} (hd : 0 ≤ d) (hk : 0 ≤ κ)
    (he : 0 ≤ e) : 0 ≤ rankLoss c m J d κ e := by
  unfold rankLoss
  positivity

theorem product_one {n c m J : ℕ} {d κ v e : ℝ} (hd : 0 ≤ d) (hk : 0 ≤ κ)
    (he : 0 ≤ e) (hv : v ≤ d-1) : 1 ≤ two (logProduct n c m J d κ v e) :=
  two_one (add_nonneg (mul_nonneg (sub_nonneg.mpr hv) (Nat.cast_nonneg n))
    (rankLoss_nonneg hd hk he))

namespace Window

variable {n D₀ c m J : ℕ} (W : Window n D₀ c m J)
include W

theorem paying_time : (J:ℝ) * width c m + D₀ ≤ n := by
  have h := W.covers_time
  have ht := W.within
  exact_mod_cast (show J * width c m + D₀ ≤ n by omega)

theorem macro_sum {p : ℕ → ℝ} {bad : ℕ → Prop} {d v e : ℝ} (κ : ℝ)
    (hd : 0 ≤ d) (hp : ∀ i < n, 1 + p i ≤ d) (hv : v * n ≤ ∑ i ∈ range n, p i)
    (he : count (range n) bad ≤ e) :
    (∑ j ∈ range J, logCap c m d κ (savings n D₀ c m p bad j)) ≤
      logProduct n c m J d κ v e := by
  have hl := W.credit_lower hd hp hv he
  have ht := mul_le_mul_of_nonneg_left W.paying_time hd
  unfold logCap logProduct rankLoss overhead
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
  linarith only [hl,ht]

theorem macro_product {p : ℕ → ℝ} {bad : ℕ → Prop} {d v e : ℝ} (κ : ℝ)
    (hd : 0 ≤ d) (hp : ∀ i < n, 1 + p i ≤ d) (hv : v * n ≤ ∑ i ∈ range n, p i)
    (he : count (range n) bad ≤ e) :
    (∏ j ∈ range J, two (logCap c m d κ (savings n D₀ c m p bad j))) ≤
      two (logProduct n c m J d κ v e) := by
  rw [product_two _ (fun j => logCap c m d κ (savings n D₀ c m p bad j))]
  exact two_mono (W.macro_sum κ hd hp hv he)

end Window

end PinnedProfiles
