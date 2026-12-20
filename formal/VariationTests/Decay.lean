import VariationTests.Diagonal
import VariationTests.Envelope

/-! From estimates for two independently chosen inputs before centering
to the short-range Gram hypothesis of the word estimate. -/

noncomputable section
namespace VariationTests
open Finset Real
open scoped InnerProductSpace

variable {J b : ℕ} {D E : Type*} [Fintype D] [Nonempty D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {C a : ℝ} {v : ℕ → ℕ → (Fin (2*J) → D) → D → E}

structure BranchBounds (J b : ℕ) (C a : ℝ)
    (v : ℕ → ℕ → (Fin (2*J) → D) → D → E) : Prop where
  decay : ∀ i < J, ∀ j < J, lag i j ≤ 2*b → ∀ k < J, ∀ l < J,
    ∀ s t d e, |⟪v i k s d, v j l t e⟫_ℝ| ≤ C / b * a ^ (3*(lag i j+k+l))
  size : ∀ i < J, ∀ k < J, ∀ s d, ‖v i k s d‖ ≤ a ^ (3*k)

def timeConstant (b : ℕ) (C a : ℝ) := 4 * envelope b C a * (1 / (1-a)) ^ 2

theorem BranchBounds.pair (h : BranchBounds J b C a v) (hb : 0 < b) (hC : 0 ≤ C)
    (ha : 0 ≤ a) (h1 : a < 1) {u w k l : ℕ} (ht : lag u w < b)
    (hk : k < J) (hl : l < J) (s t : Fin (2*J) → D) (d e : D) :
    |⟪if onTime J u k then centered (v (u-k) k s) d else 0,
       if onTime J w l then centered (v (w-l) l t) e else 0⟫_ℝ| ≤
       4 * (envelope b C a * a ^ lag u w * a ^ k * a ^ l) := by
  have hn := envelope_nonneg b hC h1
  by_cases hu : onTime J u k
  · by_cases hw : onTime J w l
    · rw [if_pos hu, if_pos hw]
      refine centered_gram _ _ _ _ (fun x y => ?_)
      have hg : lag (u-k+k) (w-l+l) < b := by
        rwa [Nat.sub_add_cancel hu.1, Nat.sub_add_cancel hw.1]
      have hh : |⟪v (u-k) k s x, v (w-l) l t y⟫_ℝ| ≤ a ^ (3*(k+l)) := by
        rw [mul_add, pow_add]
        refine (abs_real_inner_le_norm _ _).trans ?_
        exact mul_le_mul (h.size _ hu.2 k hk s x) (h.size _ hw.2 l hl t y)
          (norm_nonneg _) (pow_nonneg ha _)
      have he := shift_envelope hb hC ha h1 hg
        (fun he => h.decay _ hu.2 _ hw.2 he _ hk _ hl s t x y) hh
      rwa [Nat.sub_add_cancel hu.1, Nat.sub_add_cancel hw.1] at he
    · rw [if_neg hw, inner_zero_right, abs_zero]
      positivity
  · rw [if_neg hu, inner_zero_left, abs_zero]
    positivity

theorem BranchBounds.diagonal_gram (h : BranchBounds J b C a v)
    (hb : 0 < b) (hC : 0 ≤ C) (ha : 0 ≤ a) (h1 : a < 1)
    {u w : ℕ} (ht : lag u w < b) (s t : Fin (2*J) → D) (d e : D) :
    |⟪diagonal J v u s d, diagonal J v w t e⟫_ℝ| ≤
      timeConstant b C a * a ^ lag u w := by
  have hn := envelope_nonneg b hC h1
  rw [diagonal, diagonal, sum_inner]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ k ∈ range J, ∑ l ∈ range J,
        4 * (envelope b C a * a ^ lag u w * a ^ k * a ^ l) := by
      refine sum_le_sum fun k hk => ?_
      rw [inner_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l hl => ?_)
      exact h.pair hb hC ha h1 ht (mem_range.mp hk) (mem_range.mp hl) s t d e
    _ = 4 * envelope b C a * (∑ k ∈ range J, a ^ k) ^ 2 * a ^ lag u w := by
      simp only [← mul_sum, ← sum_mul]
      ring
    _ ≤ _ := by
      unfold timeConstant
      gcongr
      exact geom_cap J ha h1

end VariationTests
