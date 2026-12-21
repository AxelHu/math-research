import ReflectedPins.LossFlags

/-! Charge every short column once. The remaining columns all use the same reserve. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins

open Shear

namespace Rows

open Threshold

variable {n p b u v a j N K : ℕ} {q E δ ε T : ℝ} (R : Rows n p q E)

variable {d w : ℝ}


theorem usable_at (hp : 0 ≤ rate p q) (hi : R.Integral) (hq : 0 < q)
    (A : Plan 1 1 d (1-d)) (hK : 0 < K) (hε : 0 < ε) (hT : 0 < T)
    (hw : 0 ≤ w) (hW : reserve A n p K E T ε ≤ w*(w*n)) (hL : R.top n ≤ 3*q/16*R.S.card)
    (i u : ℕ) (hu : w*n ≤ ((u+1 : ℕ):ℝ)) :
    q*(R.fails u T (q*point i)).card ≤ q*(bound i*R.S.card)+4*(w*n) := by
  have hx := point_min i
  have hy : 0 < point i := by linarith only [hx]
  have hh := R.usable hp hi A hK hε hT (mul_pos hq hy)
    (hW.trans (mul_le_mul_of_nonneg_left hu hw))
  have hz := mul_le_mul_of_nonneg_left (bound_info i).2.2
    (mul_nonneg hq.le (Nat.cast_nonneg (α:=ℝ) R.S.card))
  have ht := mul_le_mul_of_nonneg_left hx (mul_nonneg hw (Nat.cast_nonneg (α:=ℝ) n))
  apply le_of_mul_le_mul_right _ hy
  linarith only [hh,hL,hz,ht]

def short (w : ℝ) (u : ℕ) := if u ∈ range ⌊w*n⌋₊ then (R.S.card:ℝ) else 0

theorem short_nn (w : ℝ) (u : ℕ) : 0 ≤ R.short w u := by
  unfold short
  split <;> positivity

theorem short_sum (hw : 0 ≤ w) :
    (∑ u ∈ R.S, R.short w u) ≤ (R.S.card:ℝ)*(w*n) := by
  have hh := indicator_bound R.S (range ⌊w*n⌋₊)
  rw [card_range] at hh
  have he (u : ℕ) : R.short w u = (R.S.card:ℝ)*(if u ∈ range ⌊w*n⌋₊ then (1:ℝ) else 0) := by
    simp [short,mul_ite]
  simp only [he,←mul_sum]
  exact mul_le_mul_of_nonneg_left (hh.trans (Nat.floor_le (by positivity))) (Nat.cast_nonneg _)

theorem charge_fails (hp : 0 ≤ rate p q) (hi : R.Integral) (hq : 0 < q)
    (A : Plan 1 1 d (1-d)) (hK : 0 < K) (hε : 0 < ε) (hT : 0 < T)
    (hw : 0 ≤ w) (hW : reserve A n p K E T ε ≤ w*(w*n)) (hL : R.top n ≤ 3*q/16*R.S.card)
    (i u : ℕ) :
    q*(R.fails u T (q*point i)).card ≤ q*(bound i*R.S.card)+4*(w*n)+q*R.short w u := by
  rcases le_total (w*n) ((u+1 : ℕ):ℝ) with hu|hu
  · exact le_add_of_le_of_nonneg (R.usable_at hp hi hq A hK hε hT hw hW hL i u hu)
      (mul_nonneg hq.le (R.short_nn _ _))
  · have he : u ∈ range ⌊w*n⌋₊ := mem_range.mpr (Nat.le_floor hu)
    have hh : (R.fails u T (q*point i)).card ≤ R.S.card := card_le_card (filter_subset _ _)
    rw [short,if_pos he]
    apply le_add_of_nonneg_of_le _ (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh) hq.le)
    have := (bound_info i).1
    positivity

end Rows

end ReflectedPins
