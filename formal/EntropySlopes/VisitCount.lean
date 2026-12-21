import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting returns to a nonintegral line

The discrete part of the earlier-visit estimate in Section 7.
A piece may be sampled on an arbitrary subset of levels.
The intercept may depend on the piece of the measure being tested.
-/

noncomputable section

open Finset

namespace EntropySlopes

/-- An integer-slope approximation at the observed levels. The label
identifies one affine piece. The number of labels need not be minimal. -/
structure Approximation (T : Finset ℕ) (H : ℕ → ℝ) (b : ℕ) (e : ℝ) where
  value : ℕ → ℝ
  label : ℕ → Fin b
  error : ∀ i ∈ T, |H i - value i| ≤ e
  integer : ∀ i ∈ T, ∀ j ∈ T, label i = label j →
    ∃ k : ℤ, value j - value i = (k : ℝ) * ((j : ℝ) - i)

/-- Distance from every integer. The proofs keep the gap on the left,
so no lower bound for a reciprocal is needed. -/
def Gap (s δ : ℝ) : Prop := ∀ k : ℤ, δ ≤ |(k : ℝ) - s|

private theorem count_one_piece {T : Finset ℕ} {x : ℕ → ℝ}
    {s δ a u : ℝ} (hδ : 0 ≤ δ) (hg : Gap s δ) (hu : 0 ≤ u)
    (hi : ∀ i ∈ T, ∀ j ∈ T, ∃ k : ℤ, x j - x i = (k : ℝ) * ((j : ℝ) - i))
    (hx : ∀ i ∈ T, |x i - (s * i + a)| ≤ u) :
    δ * T.card ≤ 2 * u + δ := by
  rcases T.eq_empty_or_nonempty with hT | hT
  · subst T
    simp only [card_empty, Nat.cast_zero, mul_zero]
    positivity
  let l := T.min' hT
  let r := T.max' hT
  have hl : l ∈ T := min'_mem _ _
  have hr : r ∈ T := max'_mem _ _
  have hlr : l ≤ r := T.min'_le _ hr
  have hsub : T ⊆ Icc l r := fun i h => mem_Icc.mpr ⟨T.min'_le i h, T.le_max' i h⟩
  have hc : (T.card : ℝ) ≤ (r : ℝ) + 1 - l := by
    have hc' := card_le_card hsub
    rw [Nat.card_Icc] at hc'
    have hc'' : T.card + l ≤ r + 1 := by omega
    rw [le_sub_iff_add_le]
    exact_mod_cast hc''
  obtain ⟨k,hk⟩ := hi l hl r hr
  have hn : 0 ≤ (r : ℝ) - l := sub_nonneg.mpr (by exact_mod_cast hlr)
  have hgap : δ * ((r : ℝ) - l) ≤ 2 * u := by
    refine (mul_le_mul_of_nonneg_right (hg k) hn).trans ?_
    rw [← abs_of_nonneg hn, ← abs_mul]
    have he : (k : ℝ) * ((r : ℝ) - l) = x r - x l := hk.symm
    rw [sub_mul, he]
    obtain ⟨hl₁, hl₂⟩ := abs_le.mp (hx _ hl)
    obtain ⟨hr₁, hr₂⟩ := abs_le.mp (hx _ hr)
    apply abs_le.mpr
    constructor <;> linarith
  exact (mul_le_mul_of_nonneg_left hc hδ).trans (by linarith)

theorem Approximation.count {T : Finset ℕ} {H : ℕ → ℝ} {b : ℕ}
    {s δ a e u : ℝ} (A : Approximation T H b e)
    (hδ : 0 ≤ δ) (hg : Gap s δ) (he : 0 ≤ e) (hu : 0 ≤ u)
    (S : Finset ℕ) (hS : S ⊆ T)
    (hx : ∀ i ∈ S, |H i - (s * i + a)| ≤ u) :
    δ * S.card ≤ (b : ℝ) * (2 * (u + e) + δ) := by
  let fiber (j : Fin b) := S.filter fun i => A.label i = j
  have h (j : Fin b) : δ * (fiber j).card ≤ 2 * (u + e) + δ := by
    apply count_one_piece (x := A.value) (a := a) hδ hg (add_nonneg hu he)
    · intro l hl r hr
      obtain ⟨hl₁, hl₂⟩ := mem_filter.mp hl
      obtain ⟨hr₁, hr₂⟩ := mem_filter.mp hr
      exact A.integer l (hS hl₁) r (hS hr₁) (hl₂.trans hr₂.symm)
    · intro i hi
      have hi' := (mem_filter.mp hi).1
      obtain ⟨h₁, h₂⟩ := abs_le.mp (hx i hi')
      obtain ⟨h₃, h₄⟩ := abs_le.mp (A.error i (hS hi'))
      apply abs_le.mpr
      constructor <;> linarith
  have hf := S.sum_fiberwise A.label (fun _ => (1 : ℝ))
  simp only [sum_const, nsmul_eq_mul, mul_one] at hf
  have ha := sum_le_sum (s := univ) (fun j _ => h j)
  rw [← mul_sum, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin] at ha
  rw [← hf]
  exact ha

end EntropySlopes
