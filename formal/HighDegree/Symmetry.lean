import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Uniform fibers in a projective permutation

For an element of projective order h, the non-fixed sites form cycles
of length h. This file isolates the counting argument once the at most
two fixed sites have been distributed among the m fibers.
-/

namespace HighDegree.Symmetry

open Finset

theorem fixed_free {m e h : ℕ} (hm : 3 ≤ m) (odd : ¬ 2 ∣ e) (hh : 1 < h)
    (f : Fin m → ℕ) (hle : ∀ i, f i ≤ e)
    (cycles : ∀ i, h ∣ e - f i) (small : ∑ i, f i ≤ 2) :
    h ∣ e ∧ ∀ i, f i = 0 := by
  have hex : ∃ i, f i = 0 := by
    by_contra hn
    have hpos : ∀ i, 1 ≤ f i := fun i => Nat.one_le_iff_ne_zero.mpr (fun h0 => hn ⟨i, h0⟩)
    have : m ≤ ∑ i, f i := by
      simpa using sum_le_sum (s := univ) (fun i _ => hpos i)
    omega
  obtain ⟨i, hi⟩ := hex
  have hd : h ∣ e := by simpa [hi] using cycles i
  have hg : h ≠ 2 := by
    intro H
    exact odd (H ▸ hd)
  refine ⟨hd, fun j => ?_⟩
  have hb : f j ≤ 2 := (single_le_sum (s := univ)
    (f := f) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans small
  have hf : h ∣ f j := (Nat.dvd_sub_iff_right (hle j) hd).mp (cycles j)
  by_contra hne
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hf
  omega

theorem order_bound {e h : ℕ} (hd : h ∣ e) (lt : h < e) :
    h * e.minFac ≤ e := by
  obtain ⟨n, hn⟩ := hd
  have hn2 : 2 ≤ n := by
    by_contra hh
    have : n = 0 ∨ n = 1 := by omega
    rcases this with h | h <;> simp [h] at hn <;> omega
  calc
    h * e.minFac ≤ h * n :=
      Nat.mul_le_mul_left _ (Nat.minFac_le_of_dvd hn2 ⟨h, by rw [hn, Nat.mul_comm]⟩)
    _ = e := hn.symm

end HighDegree.Symmetry
