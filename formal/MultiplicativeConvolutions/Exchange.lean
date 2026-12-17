import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
The finite exchange test uses tilted nested grids. This file handles
the honest floor boundaries, weighted swaps, and selection of a window
for all competing exchanges at once.
-/

namespace MultiplicativeConvolutions

noncomputable section

theorem nested_strict {x y s : ℝ} {m : ℤ} (hm : 0 < m)
    {a : ℤ} (hs : (m-1 : ℝ) * s = a) (h : ⌊x+s⌋ < ⌊y+s⌋) :
    ⌊m*x+s⌋ < ⌊m*y+s⌋ := by
  have h1 : x+s < (⌊y+s⌋ : ℝ) := by
    have ht : (⌊x+s⌋ : ℝ) + 1 ≤ (⌊y+s⌋ : ℝ) := by exact_mod_cast h
    exact (Int.lt_floor_add_one _).trans_le ht
  have h2 := Int.floor_le (y+s)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hh : m*x+s < ((m*⌊y+s⌋-a : ℤ) : ℝ) := by
    push_cast
    nlinarith [mul_lt_mul_of_pos_left h1 hm']
  have hl : ((m*⌊y+s⌋-a : ℤ) : ℝ) ≤ m*y+s := by
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h2 hm'.le]
  exact (Int.floor_lt.mpr hh).trans_le (Int.le_floor.mpr hl)

theorem grids_nest {x y : ℝ} {q : ℕ} (hq : 0 < q) (i : ℕ)
    (h : ⌊((q : ℝ)^2+1)*x + i/q⌋ = ⌊((q : ℝ)^2+1)*y + i/q⌋) :
    ⌊x + (i : ℝ)/q⌋ = ⌊y + (i : ℝ)/q⌋ := by
  have hm : (0 : ℤ) < (q : ℤ)^2 + 1 := by positivity
  have hs : (((((q : ℤ)^2 + 1 : ℤ) : ℝ))-1) * ((i : ℝ)/q) = ((q*i : ℤ) : ℝ) := by
    push_cast
    field_simp
    ring
  push_cast at hs
  by_contra hne
  rcases lt_or_gt_of_ne hne with hh | hh
  · have hlt := nested_strict (m := (q : ℤ)^2 + 1) hm (a := q*i)
      (s := (i : ℝ)/q) (by push_cast; exact hs) hh
    push_cast at hlt
    exact hlt.ne h
  · have hlt := nested_strict (m := (q : ℤ)^2 + 1) hm (a := q*i)
      (s := (i : ℝ)/q) (by push_cast; exact hs) hh
    push_cast at hlt
    exact hlt.ne h.symm

theorem boundary {x y : ℝ} {q : ℕ} (hq : 0 < q) (i : Fin q)
    (hxy : x ≤ y) (h : ⌊(x+i.val)/q⌋ ≠ ⌊(y+i.val)/q⌋) :
    ∃ z : ℤ, x < ((q*z-i.val : ℤ) : ℝ) ∧ ((q*z-i.val : ℤ) : ℝ) ≤ y := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have ha := Int.floor_mono (div_le_div_of_nonneg_right
    (add_le_add_left hxy (i.val : ℝ)) hq'.le)
  have hb : ⌊(x+i.val)/q⌋ < ⌊(y+i.val)/q⌋ := lt_of_le_of_ne ha h
  refine ⟨⌊(y+i.val)/q⌋, ?_, ?_⟩
  · push_cast
    linarith [(div_lt_iff₀ hq').mp (Int.floor_lt.mp hb)]
  · push_cast
    linarith [(le_div_iff₀ hq').mp (Int.floor_le ((y+i.val)/q))]

theorem one_bad_shift {x y : ℝ} {q : ℕ} (hq : 0 < q) (i j : Fin q)
    (hxy : x ≤ y) (hclose : y-x < 1)
    (hi : ⌊(x+i.val)/q⌋ ≠ ⌊(y+i.val)/q⌋)
    (hj : ⌊(x+j.val)/q⌋ ≠ ⌊(y+j.val)/q⌋) : i = j := by
  obtain ⟨a, ha, ha'⟩ := boundary hq i hxy hi
  obtain ⟨b, hb, hb'⟩ := boundary hq j hxy hj
  have he : (q*a-i.val : ℤ) = q*b-j.val := by
    have hm : ((q*a-i.val : ℤ) : ℝ) < ((q*b-j.val : ℤ) : ℝ) + 1 := by linarith
    have hn : ((q*b-j.val : ℤ) : ℝ) < ((q*a-i.val : ℤ) : ℝ) + 1 := by linarith
    have hp : (q*a-i.val : ℤ) < q*b-j.val+1 := by exact_mod_cast hm
    have hp' : (q*b-j.val : ℤ) < q*a-i.val+1 := by exact_mod_cast hn
    omega
  have hp : (0 : ℤ) ≤ q := by positivity
  have hi' := i.isLt
  have hj' := j.isLt
  rcases lt_trichotomy a b with h|h|h
  · have hl : a+1 ≤ b := by omega
    have hh := mul_le_mul_of_nonneg_left hl hp
    rw [mul_add, mul_one] at hh
    omega
  · subst b
    omega
  · have hl : b+1 ≤ a := by omega
    have hh := mul_le_mul_of_nonneg_left hl hp
    rw [mul_add, mul_one] at hh
    omega

theorem swap_preserves {A : Type*} [Fintype A] (w : A → ℝ) (f : A → A)
    (hf : Function.Involutive f) (hw : ∀ a, w (f a) = w a) (g : A → ℝ) :
    ∑ a, w a * g (f a) = ∑ a, w a * g a := by
  have HE : ∑ a, w (f a) * g (f a) = ∑ a, w a * g a :=
    Equiv.sum_comp (hf.toPerm) (fun a => w a * g a)
  simpa only [hw] using HE

/-- Once a universal upper bound holds per window, a single small
increment works for all couplings; the search is independent of them. -/
theorem common_window {A : Type*} (J : ℕ → ℝ) (score : ℕ → A → ℝ)
    (N : ℕ) (c e : ℝ)
    (hg : c * (J N - J 0) < (N : ℝ) * e)
    (h : ∀ j, j < N → ∀ a, score j a ≤ e + c * (J (j+1) - J j)) :
    ∃ j < N, ∀ a, score j a ≤ 2*e := by
  have hb : ∃ j < N, c * (J (j+1) - J j) ≤ e := by
    by_contra! hn
    have he : ∑ j ∈ Finset.range N, e ≤
        ∑ j ∈ Finset.range N, c * (J (j+1) - J j) :=
      Finset.sum_le_sum fun j hj => (hn j (Finset.mem_range.mp hj)).le
    rw [← Finset.mul_sum, Finset.sum_range_sub, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at he
    exact hg.not_ge he
  obtain ⟨j,hj,he⟩ := hb
  exact ⟨j,hj,fun a => (h j hj a).trans (by linarith)⟩

end
end MultiplicativeConvolutions
