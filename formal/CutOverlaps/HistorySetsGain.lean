import CutOverlaps.HistorySetsCost
import CutOverlaps.HistorySetsRoot

/-! Polynomial retention leaves unbounded weight below the
pressure root, uniformly over the chosen subset. -/

noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.History.Sets
open DistinctPressure.Pressure
variable {A : Type*} {f : A → ℂ → ℂ} {Ω K : Set ℂ} {o x y : ℂ} {n m : ℕ}
    {a b : Function.End Ω}


variable [Fintype A] [Nonempty A] {F : OpenFamily Ω f} {s t : ℝ}

variable {L d k : ℕ} {u v z : Function.End Ω}

theorem Core.retained_growth (c : Core F K) (hs : 0 ≤ s) (pos : 0 < pressure K F s)
    {C : ℝ} (hC : 0 < C) (k : ℕ) (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ E : Finset (Function.End Ω),
      C * Z K F s n ≤ ((n:ℝ)+1)^k * part E (scale K) s →
      B < part E (scale K) s := by
  let q := (2:ℝ) ^ pressure K F s
  have high : 1 < q := Real.one_lt_rpow (by norm_num) pos
  have big : 0 < max B 1 := zero_lt_one.trans_le (le_max_right _ _)
  filter_upwards [polynomial (div_pos hC big) high (d := 1) (by decide) k,
    eventually_gt_atTop 0] with n price hn
  rw [Nat.div_one,div_mul_eq_mul_div] at price
  have le : q^n ≤ Z K F s n := by
    apply (bits_le_iff (pow_pos (one_pos.trans high) n) (c.Z_pos s n)).mp
    unfold q
    rw [bits_pow,bits_two_rpow,mul_comm]
    exact c.level_gain hs hn
  intro E gain
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ ((n:ℝ)+1)^k)
  exact (mul_le_mul_of_nonneg_left (le_max_left B 1) (by positivity)).trans_lt
    (((lt_div_iff₀ big).mp price).trans_le
      ((mul_le_mul_of_nonneg_left le hC.le).trans gain))

end CutOverlaps.History.Sets
