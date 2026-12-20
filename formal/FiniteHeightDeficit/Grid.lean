import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
An arbitrary increasing grid suffices. Cells cut by one positive ray
inject into the antidiagonal indices via the sum of the two coordinates.
-/

noncomputable section
namespace FiniteHeightDeficit
open Finset

variable {X : ℕ → ℝ} {n : ℕ} {r : ℝ} {S : Finset ℝ}

def grid (n : ℕ) := range n ×ˢ range n

def touched (X : ℕ → ℝ) (n : ℕ) (r : ℝ) :=
  (grid n).filter fun z =>
    X z.1 * r < X (z.2+1) ∧ X z.2 < X (z.1+1) * r

def clear (X : ℕ → ℝ) (n : ℕ) (S : Finset ℝ) :=
  grid n \ S.biUnion (touched X n)

theorem touched_mono (hX : Monotone X) (hr : 0 < r) {i j k l : ℕ}
    (ha : (i,j) ∈ touched X n r) (hb : (k,l) ∈ touched X n r)
    (hik : i < k) : j ≤ l := by
  by_contra! hlj
  have h₁ : X j < X (i+1) * r := (mem_filter.mp ha).2.2
  have h₂ : X k * r < X (l+1) := (mem_filter.mp hb).2.1
  exact h₂.not_ge ((hX hlj).trans (h₁.le.trans (mul_le_mul_of_nonneg_right (hX hik) hr.le)))

theorem ray_count (hX : Monotone X) (hr : 0 < r) (n : ℕ) :
    (touched X n r).card ≤ 2*n := by
  calc
    _ ≤ (range (2*n)).card := by
      apply card_le_card_of_injOn (fun z : ℕ × ℕ => z.1 + z.2)
      · intro z hz
        have h := (mem_filter.mp hz).1
        simp only [grid,mem_product,mem_range] at h
        exact mem_range.mpr (by dsimp; omega)
      · rintro ⟨i,j⟩ ha ⟨k,l⟩ hb he
        change i+j = k+l at he
        rcases lt_trichotomy i k with h|h|h
        · have := touched_mono hX hr ha hb h
          omega
        · exact Prod.ext h (by dsimp; omega)
        · have := touched_mono hX hr hb ha h
          omega
    _ = _ := card_range _

theorem clear_count (hX : Monotone X) (hS : ∀ r ∈ S, 0 < r) (n : ℕ) :
    n*n ≤ (clear X n S).card + S.card*(2*n) := by
  have hc : (S.biUnion (touched X n)).card ≤ S.card * (2*n) := by
    refine card_biUnion_le.trans ?_
    refine (sum_le_sum (s := S) (g := fun _ => 2*n)
      (fun r hr => ray_count hX (hS r hr) n)).trans_eq ?_
    simp
  have hh := card_le_card_sdiff_add_card (s := grid n) (t := S.biUnion (touched X n))
  have he : (grid n).card = n*n := by simp [grid]
  rw [he] at hh
  exact hh.trans (Nat.add_le_add_left hc _)

theorem clear_half (hX : Monotone X) (hS : ∀ r ∈ S, 0 < r)
    (hn : 4*S.card ≤ n) : n*n ≤ 2*(clear X n S).card := by
  have h := clear_count hX hS n
  nlinarith only [h,Nat.mul_le_mul_right n hn]

theorem no_cut {i j : ℕ} (hX : ∀ k, 0 ≤ X k)
    (h : (i,j) ∈ clear X n S) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hs : 0 < u → 0 < v → u/v ∈ S) :
    X i * u ≥ X (j+1) * v ∨ X (i+1) * u ≤ X j * v := by
  rcases hu.eq_or_lt with h₀|h₀
  · right
    rw [← h₀,mul_zero]
    exact mul_nonneg (hX j) hv
  rcases hv.eq_or_lt with h₁|h₁
  · left
    rw [← h₁,mul_zero]
    exact mul_nonneg (hX i) hu
  obtain ⟨hg,hh⟩ := mem_sdiff.mp h
  by_contra! hc
  apply hh
  apply mem_biUnion.mpr
  refine ⟨u/v,hs h₀ h₁,mem_filter.mpr ⟨hg,?_⟩⟩
  change X i * (u/v) < X (j+1) ∧ X j < X (i+1) * (u/v)
  rw [← mul_div_assoc,← mul_div_assoc,div_lt_iff₀ h₁,lt_div_iff₀ h₁]
  exact hc

end FiniteHeightDeficit
