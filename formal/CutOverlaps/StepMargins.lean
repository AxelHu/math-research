import CutOverlaps.StepSeparate
import CutOverlaps.GroupGainInput
import CutOverlaps.GridErrors

/-! Parameters for seeing a word at a detected scale. The crossing
factor and the required neighbourhood of either anchor are fixed
before the horizon and before choosing a continuation length. -/

noncomputable section
namespace CutOverlaps.Step
open Phase GroupGain TestGeometry

structure Margins (a b η : ℝ) (D : ℕ) where
  β : ℝ
  α : ℝ
  ξ : ℝ
  K : ℕ
  start : 0 < β
  early : β < 1
  pos : 0 < α
  fresh : 0 < ξ
  reach : 2*α*2^D ≤ a*β
  short : b*β ≤ η/4
  small : ξ*β ≤ η*α/32
  fine : ∀ k ≥ K, 1 ≤ α*(2:ℝ)^k ∧ 1 ≤ η/4*(2:ℝ)^k ∧
    1 ≤ η*α/32*(2:ℝ)^k

theorem margins {a b η : ℝ} (pa : 0 < a) (pb : 0 < b) (h : 0 < η) (D : ℕ) :
    Nonempty (Margins a b η D) := by
  let β := min (1/2:ℝ) (η/4/b)
  have hβ : 0 < β := by unfold β; positivity
  have small : β < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let α := a * β / (2 * 2^D)
  have hα : 0 < α := by unfold α; positivity
  let ξ := η*α/32
  have hx : 0 < ξ := by unfold ξ; positivity
  let r := min α (min (η/4) ξ)
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨K,large⟩ := pow_unbounded_of_one_lt (1/r) (by norm_num : (1:ℝ)<2)
  refine ⟨⟨β,α,ξ,K,hβ,small,hα,hx,?_,?_,mul_le_of_le_one_right hx.le small.le,?_⟩⟩
  · unfold α
    exact le_of_eq (by field_simp)
  · rw [mul_comm]
    exact (le_div_iff₀ pb).mp (min_le_right _ _)
  intro k hk
  have le := large.le.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hk)
  have one := (div_le_iff₀' hr).mp le
  have ok (z : ℝ) (hz : r ≤ z) := one.trans
    (mul_le_mul_of_nonneg_right hz (by positivity : 0 ≤ (2:ℝ)^k))
  exact ⟨ok _ (min_le_left _ _),ok _ ((min_le_right _ _).trans (min_le_left _ _)),
    ok ξ ((min_le_right _ _).trans (min_le_right _ _))⟩

theorem rounded (L : ℕ) (x y : ℝ) :
    |(bin L x:ℝ)-bin L y| ≤ |x-y|/period L + 1 ∧
    |x-y|/period L ≤ |(bin L x:ℝ)-bin L y| + 1 := by
  have hx := Int.floor_le (x / period L)
  have hy := Int.floor_le (y / period L)
  have kx := Int.lt_floor_add_one (x / period L)
  have ky := Int.lt_floor_add_one (y / period L)
  have h := (period_pos L).le
  rw [← abs_of_nonneg h, ← abs_div, sub_div]
  unfold bin
  constructor
  · apply abs_le.mpr
    have h₀ := le_abs_self (x / period L - y / period L)
    have h₁ := neg_le_abs (x / period L - y / period L)
    constructor <;> linarith
  · apply abs_le.mpr
    have h₀ := le_abs_self ((⌊x / period L⌋:ℝ) - ⌊y / period L⌋)
    have h₁ := neg_le_abs ((⌊x / period L⌋:ℝ) - ⌊y / period L⌋)
    constructor <;> linarith

end CutOverlaps.Step
