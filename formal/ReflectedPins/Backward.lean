import ReflectedPins.ShiftBills

/-! Reversing at a low column gives a binary-cost band with the smoothed shift density as its incoming path. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins

namespace Shear

def turnCost (n p K : ℕ) (E T ε : ℝ) :=
  1+K+(n:ℝ)/K+(T+K*(E+p))/ε

namespace Band

variable {n p i j u k N K v : ℕ} {q E δ ε T : ℝ} (D : Band n p q E)

def steady (T : ℝ) (i v : ℕ) : ℝ := if D.line v ≤ T ∧ D.c v ≤ i then 1 else 0
def low (ε : ℝ) (i v : ℕ) : ℝ := if D.α v ≤ i+ε then 1 else 0
def lowerDensity (u : ℕ) (δ : ℝ) := ∀ j ≤ u+1, δ*j ≤ seg D.P 0 j

theorem steady_one (hs : D.steady T i v = 1) : D.line v ≤ T ∧ D.c v ≤ i := by
  by_contra h
  exact zero_ne_one ((if_neg h : D.steady T i v=0).symm.trans hs)

theorem turn_item (hε : 0 < ε) (hi : D.c v ≤ i) (j K : ℕ) :
    max (smooth D.P K j-D.low ε i (v-j)) 0 ≤ (smooth D.P K j*D.loss v j)/ε := by
  obtain ⟨hn,hu⟩ := smooth_unit D.activity K j
  have h := div_nonneg (mul_nonneg hn (D.loss_nn v j)) hε.le
  unfold low
  split
  · rw [max_eq_right (by linarith only [hu])]
    exact h
  · rename_i ht
    rw [sub_zero,max_eq_left hn]
    apply (le_div_iff₀ hε).mpr
    apply mul_le_mul_of_nonneg_left _ hn
    apply le_max_of_le_left
    linarith only [lt_of_not_ge ht,hi]

theorem turn_row (hK : 0 < K) (hε : 0 < ε) (hu : u < n)
    (hj : j < u+1) (hs : D.steady T i (u-j) = 1) :
    (∑ w ∈ range (u+1-j), max (smooth D.P K w-D.low ε i (u-(j+w))) 0)
      ≤ (T+K*(E+p))/ε := by
  obtain ⟨ht,hi⟩ := D.steady_one hs
  rw [show u+1-j=u-j+1 by omega]
  simp only [Nat.sub_add_eq]
  have hh := sum_le_sum (s:=range (u-j+1)) fun w _ =>
    D.turn_item hε hi w K
  simp only [div_eq_mul_inv,←sum_mul] at hh ⊢
  exact hh.trans (mul_le_mul_of_nonneg_right
    ((D.smoothed_line hK (show u-j < n by omega)).trans (add_le_add ht le_rfl))
    (inv_nonneg.mpr hε.le))

def turn (hK : 0 < K) (hε : 0 < ε) (hu : u < n) (ht : D.line u ≤ T)
    (hi : D.c u ≤ i) (hd : 0 ≤ δ) (hf : D.lowerDensity u δ) :
    Band (u+1) 1 δ (turnCost n p K E T ε) where
  P := fun v => D.steady T i (u-v)
  c := fun v => D.low ε i (u-v)
  α := smooth D.P K
  start := by simp [steady,ht,hi]
  binary := by intro v; unfold steady; split <;> simp
  unit := fun j => by simpa only [Nat.cast_one] using smooth_unit D.activity K j
  cost := by intro j; unfold low; split <;> norm_num
  integral := by intro j; unfold low;split;exact ⟨1,by simp⟩;exact ⟨0,by simp⟩
  size := by
    have h := (D.line_nn _).trans ht
    have := D.pay_pos
    unfold turnCost
    exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_nonneg_right
      (Nat.cast_nonneg _)) (by positivity)) (by positivity)
  pos := hd
  floor := by
    intro k hk
    apply (hf k hk).trans
    apply (smooth_input D.activity hK k).trans
    have h := (D.line_nn _).trans ht
    have := D.pay_pos
    apply add_le_add le_rfl
    unfold turnCost
    exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_nonneg_left
      zero_le_one) (by positivity)) (by positivity)
  change := by
    have h := (D.line_nn _).trans ht
    have := D.pay_pos
    apply (smooth_variation D.activity hK _).trans
    have hh := div_le_div_of_nonneg_right (Nat.cast_le.mpr hu : ((u+1:ℕ):ℝ) ≤ n)
      (Nat.cast_nonneg (α:=ℝ) K)
    unfold turnCost
    exact le_add_of_le_of_nonneg (hh.trans (le_add_of_nonneg_left (by positivity))) (by positivity)
  row := by
    intro j hj hs
    apply (D.turn_row hK hε hu hj hs).trans
    have h := (D.line_nn _).trans ht
    have := D.pay_pos
    unfold turnCost
    have hh : 0 ≤ (T+K*(E+p))/ε := by positivity
    linarith only [hh,Nat.cast_nonneg (α:=ℝ) K,
      div_nonneg (Nat.cast_nonneg (α:=ℝ) n) (Nat.cast_nonneg (α:=ℝ) K)]

end Band

end Shear

end ReflectedPins
