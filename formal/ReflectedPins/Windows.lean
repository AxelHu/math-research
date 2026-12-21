import ReflectedPins.TrimRows

/-! Variation of the truncated sliding window of a monotone information path, including the terminal drop. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins


namespace Sliding

variable {n ℓ : ℕ} {L : ℝ} {f : ℕ → ℝ}

def value (f : ℕ → ℝ) (n ℓ : ℕ) (L : ℝ) (i : ℕ) :=
  if i+ℓ ≤ n then min ((f (i+ℓ)-f i)/(ℓ:ℝ)) L else 0

theorem bounds (h : Monotone f) (hL : 0 ≤ L) (i : ℕ) :
    0 ≤ value f n ℓ L i ∧ value f n ℓ L i ≤ L := by
  unfold value
  split
  · exact ⟨le_min (div_nonneg (sub_nonneg.mpr (h (Nat.le_add_right _ _)))
      (Nat.cast_nonneg _)) hL,min_le_right _ _⟩
  · exact ⟨le_rfl,hL⟩

theorem step (h : Monotone f) (i : ℕ) (hi : i < n-ℓ) :
    |value f n ℓ L (i+1)-value f n ℓ L i| ≤
      ((f (i+1+ℓ)-f (i+ℓ))+(f (i+1)-f i))/(ℓ:ℝ) := by
  unfold value
  rw [if_pos (by omega : i+1+ℓ ≤ n),if_pos (by omega : i+ℓ ≤ n)]
  apply le_trans (cap_diff _ _ _)
  rw [←sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg _ : 0 ≤ (ℓ:ℝ))]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact abs_le.mpr ⟨by linarith only [h (show i+ℓ ≤ i+1+ℓ by omega)],
    by linarith only [h (show i ≤ i+1 by omega)]⟩

theorem interior (h : Monotone f) (hc : ℓ ≤ n) :
    (∑ i ∈ range (n-ℓ), |value f n ℓ L (i+1)-value f n ℓ L i|) ≤
      2*(f n-f 0)/(ℓ:ℝ) := by
  apply le_trans (sum_le_sum fun i hi => step h i (mem_range.mp hi))
  simp only [div_eq_mul_inv,←sum_mul]
  rw [sum_add_distrib,sum_range_sub (fun i => f (i+ℓ)),sum_range_sub f,
    Nat.sub_add_cancel hc,zero_add]
  apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  linarith only [h (show n-ℓ ≤ n by omega),h (Nat.zero_le ℓ)]

theorem terminal (h : Monotone f) (hL : 0 ≤ L) :
    (∑ i ∈ Ico (n-ℓ) n, |value f n ℓ L (i+1)-value f n ℓ L i|) ≤ L := by
  rw [sum_eq_single (n-ℓ)]
  · have hi := bounds (n:=n) (ℓ:=ℓ) h hL (n-ℓ+1)
    have hj := bounds (n:=n) (ℓ:=ℓ) h hL (n-ℓ)
    exact abs_le.mpr ⟨by linarith only [hi.1,hj.2], by linarith only [hi.2,hj.1]⟩
  · intro i hi he
    have := (mem_Ico.mp hi).1
    simp [value,show ¬i+ℓ ≤ n by omega,show ¬i+1+ℓ ≤ n by omega]
  · intro he
    by_cases hle : n < ℓ
    · simp [value,show ¬n-ℓ+ℓ ≤ n by omega,show ¬n-ℓ+1+ℓ ≤ n by omega]
    have hz : ℓ = 0 := by rw [mem_Ico] at he;omega
    simp [hz,value,min_eq_left hL]

theorem variation (h : Monotone f) (hL : 0 ≤ L) (hc : ℓ ≤ n) :
    (∑ i ∈ range n, |value f n ℓ L (i+1)-value f n ℓ L i|) ≤
      2*(f n-f 0)/(ℓ:ℝ)+L := by
  rw [←sum_range_add_sum_Ico _ (Nat.sub_le n ℓ)]
  exact add_le_add (interior h hc) (terminal h hL)

end Sliding

end ReflectedPins
