import QuarterGap.Window
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp

/-! Elementary counting for actual floor observations and a dyadic
family of dilation parameters. All points are in units of the fine mesh. -/

noncomputable section

namespace QuarterGap

open Finset Real

theorem integer_count (s : Finset ℤ) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ x ∈ s, ∀ y ∈ s, (x : ℝ) - y ≤ R) : (s.card : ℝ) ≤ R + 1 := by
  rcases s.eq_empty_or_nonempty with he|hs
  · rw [he,card_empty,Nat.cast_zero]
    positivity
  have hsub : s ⊆ Icc (s.min' hs) (s.max' hs) := by
    intro x hx
    exact mem_Icc.mpr ⟨s.min'_le x hx,s.le_max' x hx⟩
  have hc := card_le_card hsub
  rw [Int.card_Icc] at hc
  have h₀ : 0 ≤ s.max' hs + 1 - s.min' hs := by
    have hm := s.min'_le _ (s.max'_mem hs)
    omega
  have hu := h _ (s.max'_mem hs) _ (s.min'_mem hs)
  apply (Nat.cast_le (α := ℝ) |>.mpr hc).trans
  rw [← Int.cast_natCast,Int.toNat_of_nonneg h₀]
  push_cast
  linarith

theorem floor_diff {x y : ℝ} (h : ⌊x⌋ = ⌊y⌋) : |x-y| ≤ 1 := by
  have hx := Int.lt_floor_add_one x
  have hy := Int.lt_floor_add_one y
  rw [h] at hx
  rw [← h] at hy
  exact abs_le.mpr ⟨by linarith [Int.floor_le x],by linarith [Int.floor_le y]⟩

def width (k i : ℕ) := exp (bits k - bits i)

theorem width_one {k i : ℕ} (h : i ≤ k) : 1 ≤ width k i :=
  Real.one_le_exp (sub_nonneg.mpr (bits_mono h))

theorem width_value (k i : ℕ) : width k i = (2 : ℝ)^k / 2^i := by
  rw [width,exp_sub,bits_exp,bits_exp]

abbrev Param (k : ℕ) := Fin (2^k)

def uniform (k : ℕ) : Law (Param k) where
  p := fun _ => 1 / (2 : ℝ)^k
  pos := fun _ => by positivity
  total := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact mul_div_cancel₀ _ (by positivity)

def dilation {k : ℕ} (m : Param k) : ℝ := 1 + m.val / (2 : ℝ)^k

theorem dilation_abs {k : ℕ} (m : Param k) : |dilation m| ≤ 2 := by
  have h : (m.val : ℝ) < (2 : ℝ)^k := by exact_mod_cast m.isLt
  have hl : (m.val : ℝ) / 2^k < 1 := (div_lt_one (by positivity)).mpr h
  unfold dilation
  rw [abs_of_nonneg (by positivity)]
  linarith

theorem uniform_weight (k : ℕ) (s : Finset (Param k)) :
    (uniform k).weight s = s.card / (2 : ℝ)^k := by
  simp only [Law.weight,uniform,sum_const,nsmul_eq_mul]
  ring

variable {A : Type*}

def observe (X Y : A → ℝ) {k : ℕ} (m : Param k) (a : A) :=
  ⌊X a + dilation m * Y a⌋

theorem observe_diff {X Y : A → ℝ} {k : ℕ} {m : Param k} {a b : A}
    (h : observe X Y m b = observe X Y m a) :
    |(X b-X a) + dilation m * (Y b-Y a)| ≤ 1 := by
  rw [show (X b-X a) + dilation m * (Y b-Y a) =
    X b + dilation m * Y b - (X a + dilation m * Y a) by ring]
  exact floor_diff h

end QuarterGap
