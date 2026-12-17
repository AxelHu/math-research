import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The copy count does not amplify the fraction of histories lost.
Offsets are selected after all terminal words have been fixed. -/
namespace ConditionalPowers
open Finset
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Count starts where at most half the independent copies are bad.
No probabilistic independence is needed in this step. -/
theorem many_starts [Nonempty ι] (b : ι → κ → ℝ)
    (hb : ∀ i j, 0 ≤ b i j) {γ : ℝ}
    (hc : ∀ i, ∑ j, b i j ≤ γ * Fintype.card κ) :
    (1-2*γ)*Fintype.card κ ≤
      ∑ j, if 2*(∑ i, b i j) ≤ (Fintype.card ι : ℝ) then (1:ℝ) else 0 := by
  let G : κ → ℝ := fun j =>
    if 2*(∑ i, b i j) ≤ (Fintype.card ι : ℝ) then 1 else 0
  have hp : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h : ∀ j, (Fintype.card ι : ℝ)*(1-G j) ≤ 2*(∑ i, b i j) := by
    intro j
    dsimp only [G]
    split_ifs with h
    · simpa using mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sum_nonneg fun i _ => hb i j)
    · simpa using (le_of_not_ge h)
  have hh := sum_le_sum (s := univ) (fun j _ => h j)
  rw [← mul_sum, ← mul_sum, sum_comm (f := fun j i => b i j), sum_sub_distrib] at hh
  have h1 := sum_le_sum (s := univ) (fun i _ => hc i)
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at hh h1
  change (1-2*γ)*Fintype.card κ ≤ ∑ j, G j
  apply (mul_le_mul_iff_right₀ hp).mp
  linarith

/-- A residue class with at least average total gain. -/
theorem good_offset [Nonempty κ] [DecidableEq κ]
    (c : ι → κ) (G : ι → ℝ) :
    ∃ j : κ, ∑ i, G i ≤ (Fintype.card κ : ℝ) * ∑ i with c i = j, G i := by
  have hs : ∑ i, G i = ∑ j, ∑ i with c i = j, G i := by
    simp only [sum_filter]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => by simp
  have he : ∑ _j : κ, (∑ i, G i) ≤
      ∑ j : κ, (Fintype.card κ : ℝ) * ∑ i with c i = j, G i := by
    rw [sum_const, card_univ, nsmul_eq_mul, ← mul_sum, ← hs]
  obtain ⟨j,-,hj⟩ := exists_le_of_sum_le univ_nonempty he
  exact ⟨j,hj⟩

theorem offset_cost {l γ η loss : ℝ}
    (hη : 0 < η) (hγ : 0 ≤ γ) (hm : 2*l*γ < η/4)
    (hlo : loss < η/4) :
    l - η < (l-η/3)*(1-2*γ) - loss := by
  nlinarith [mul_nonneg hη.le hγ]

end ConditionalPowers
