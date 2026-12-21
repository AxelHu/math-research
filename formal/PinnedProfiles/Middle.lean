import PinnedProfiles.Aggregate

/-! Explicit cost of omitting the last spatial steps of the depth window. -/

noncomputable section
open Finset SpreadProjections
open scoped Classical

namespace PinnedProfiles


def middle (n D₀ b : ℕ) (ζ : ℝ) (j : ℕ) : Prop :=
  (D₀:ℝ) + ((j:ℝ) + 1) * b ≤ (1 - 3*ζ) * n

namespace Window

variable {n D₀ c m J : ℕ} (W : Window n D₀ c m J)
include W

theorem width_pos : 0 < (width c m : ℝ) := by
  exact_mod_cast (show 0 < width c m from Nat.mul_pos (Nat.succ_pos _) W.positive)

theorem omitted_middle {ζ : ℝ} (hz : 0 < ζ) :
    count (range J) (fun j => ¬middle n D₀ (width c m) ζ j) * width c m ≤
      3*ζ*n + width c m := by
  let E j := ¬middle n D₀ (width c m) ζ j
  let S := (range J).filter E
  have hS : count (range J) E = (S.card : ℝ) := by
    rw [count_card]
    unfold S
    convert rfl using 4
  change count (range J) E * _ ≤ _
  rw [hS]
  by_cases hs : S.Nonempty
  · let j := S.min' hs
    have hj : j ∈ S := S.min'_mem hs
    have hj' := (mem_range.mp (mem_filter.mp hj).1).le
    have ht : S ⊆ Ico j J := fun i hi =>
      mem_Ico.mpr ⟨S.min'_le i hi,mem_range.mp (mem_filter.mp hi).1⟩
    have hcard := card_le_card ht
    rw [Nat.card_Ico] at hcard
    have hbound : (S.card:ℝ) ≤ (J:ℝ)-j := by
      rw [← Nat.cast_sub hj']
      exact_mod_cast hcard
    have he : (1-3*ζ)*n < (D₀:ℝ) + ((j:ℝ)+1)*width c m :=
      lt_of_not_ge (mem_filter.mp hj).2
    linarith only [W.paying_time,he,mul_le_mul_of_nonneg_right hbound W.width_pos.le]
  · rw [not_nonempty_iff_eq_empty.mp hs,card_empty,Nat.cast_zero,zero_mul]
    positivity

theorem long_enough {ζ : ℝ} (hz : 0 < ζ)
    (ht : (n:ℝ) ≤ (3/2) * J * width c m) (hj : 1 ≤ ζ * J) :
    count (range J) (fun j => ¬middle n D₀ (width c m) ζ j) ≤ (18*ζ)/3 * J := by
  apply le_of_mul_le_mul_right _ W.width_pos
  linarith only [W.omitted_middle hz, mul_le_mul_of_nonneg_left ht hz.le,
    mul_le_mul_of_nonneg_right hj W.width_pos.le,W.width_pos]

theorem enough_time (hs : (D₀:ℝ) + width c m ≤ n/3) :
    (n:ℝ) ≤ (3/2) * J * width c m := by
  have hh := Nat.mod_add_div (n-D₀) (width c m)
  have hp : 0 < width c m := by exact_mod_cast W.width_pos
  have hr := Nat.mod_lt (n-D₀) hp
  rw [← W.steps, mul_comm (width c m) J] at hh
  have h1 := W.within
  have ht : (n:ℝ) ≤ (D₀:ℝ) + width c m + J * width c m := by
    exact_mod_cast (show n ≤ D₀ + width c m + J * width c m by omega)
  linarith

end Window

end PinnedProfiles
