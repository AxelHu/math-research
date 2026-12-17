import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Backward integer coding of real phases. The terminal integer and the
bounded rounding errors at bad links determine the initial unit cell.
Ratios may vary between every two representatives and may be negative.
-/

namespace MultiplicativeConvolutions

noncomputable section

def correction (c x y : ℝ) : ℤ := round x - round (c * (round y : ℝ))

theorem phase_error {x y c u : ℝ} (h : x = c*y)
    (hx : |x - round x| ≤ u) (hy : |y - round y| ≤ u) :
    |c * (round y : ℝ) - round x| ≤ (1+|c|)*u := by
  have he : c * (round y : ℝ) - round x = c * ((round y : ℝ)-y) + (x-round x) := by
    rw [h]
    ring
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_sub_comm (round y : ℝ), add_mul, one_mul, add_comm u]
  exact add_le_add (mul_le_mul_of_nonneg_left hy (abs_nonneg _)) hx

theorem good_link {x y c u : ℝ} (h : x = c*y)
    (hx : |x - round x| ≤ u) (hy : |y - round y| ≤ u)
    (hu : (1+|c|)*u < 1/2) : correction c x y = 0 := by
  have hh := abs_lt.mp (lt_of_le_of_lt (phase_error h hx hy) hu)
  exact sub_eq_zero.mpr (round_eq_iff.mpr ⟨by linarith, by linarith⟩).symm

theorem any_link {x y c : ℝ} (h : x = c*y)
    (K : ℕ) (hk : (1+|c|)*(1/2)+1/2 ≤ (K : ℝ)) :
    correction c x y ∈ Finset.Icc (-(K : ℤ)) K := by
  have hx := phase_error h (abs_sub_round x) (abs_sub_round y)
  have hy := abs_sub_round (c * (round y : ℝ))
  have ha : |(correction c x y : ℝ)| ≤ (K : ℝ) := by
    rw [correction, Int.cast_sub]
    rw [abs_sub_comm] at hx
    exact (abs_sub_le (round x : ℝ) (c * (round y : ℝ)) _).trans
      ((add_le_add hx hy).trans hk)
  exact Finset.mem_Icc.mpr (by exact_mod_cast abs_le.mp ha)

theorem correction_unique {x y x' y' c : ℝ}
    (hc : correction c x y = correction c x' y')
    (ht : round y = round y') : round x = round x' := by
  unfold correction at hc
  rw [ht] at hc
  omega

/-- Each frequency is in a different initial nearest-integer cell.
At good links the allowed set R can be the singleton {0}. -/
theorem phase_count {n : ℕ} {ι : Type*} [Fintype ι] (v : ι → Fin (n+1) → ℝ)
    (c : Fin n → ℝ) (R : Fin n → Finset ℤ) (terminal : Finset ℤ)
    (hi : Function.Injective fun i => round (v i 0))
    (ht : ∀ i, round (v i (Fin.last n)) ∈ terminal)
    (hr : ∀ i j, correction (c j) (v i j.castSucc) (v i j.succ) ∈ R j) :
    Fintype.card ι ≤ terminal.card * ∏ j, (R j).card := by
  let code (i : ι) : (↥terminal) × ((j : Fin n) → ↥(R j)) :=
    (⟨_, ht i⟩, fun j => ⟨_, hr i j⟩)
  have he : Function.Injective code := by
    intro i k hik
    have ht' : round (v i (Fin.last n)) = round (v k (Fin.last n)) :=
      congrArg (fun x => x.1.val) hik
    have ha (j : Fin (n+1)) : round (v i j) = round (v k j) := by
      induction j using Fin.reverseInduction with
      | last => exact ht'
      | cast j ih =>
        exact correction_unique (c := c j) (congrArg (fun x => (x.2 j).val) hik) ih
    exact hi (ha 0)
  simpa only [Fintype.card_prod, Fintype.card_pi, Fintype.card_coe] using
    Fintype.card_le_of_injective code he

end
end MultiplicativeConvolutions
