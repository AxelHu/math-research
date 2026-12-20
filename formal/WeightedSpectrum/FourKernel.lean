import WeightedSpectrum.FourGeometry
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Jensen

/-! Two finite estimates for the power sum. A covering relation can
have arbitrary row size if its columns have bounded cardinality. A
mixture has at least the average power sum of its normalized rows. -/

noncomputable section
namespace WeightedSpectrum.Four
open Finset
open Affine (root root_nonneg root_sum_le)

theorem root_mono {x y : ℝ} (h : 0 ≤ x) (he : x ≤ y) : root x ≤ root y :=
  Real.rpow_le_rpow h he (by norm_num)

theorem limited_sum {A B : Finset ℕ} {f g : ℕ → ℝ} (D : ℕ → Finset ℕ)
    {K : ℕ} (hk : ∀ j ∈ B, (D j).card ≤ K) (hg : ∀ j ∈ B, 0 ≤ g j)
    (h : ∀ i ∈ A, f i ≤ ∑ j ∈ B with i ∈ D j, g j) :
    ∑ i ∈ A, f i ≤ K * ∑ j ∈ B, g j := by
  refine (sum_le_sum h).trans ?_
  simp only [sum_filter]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun j hj => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hsub : A.filter (· ∈ D j) ⊆ D j := fun _ hi => (mem_filter.mp hi).2
  exact mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ((card_le_card hsub).trans (hk _ hj))) (hg _ hj)

theorem limited_root {A B : Finset ℕ} {f g : ℕ → ℝ} (D : ℕ → Finset ℕ)
    {K : ℕ} (hk : ∀ j ∈ B, (D j).card ≤ K) (hf : ∀ i ∈ A, 0 ≤ f i)
    (hg : ∀ j ∈ B, 0 ≤ g j)
    (h : ∀ i ∈ A, f i ≤ ∑ j ∈ B with i ∈ D j, g j) :
    ∑ i ∈ A, root (f i) ≤ K * ∑ j ∈ B, root (g j) := by
  apply limited_sum D hk (fun j hj => root_nonneg (hg j hj))
  intro i hi
  exact (root_mono (hf i hi) (h i hi)).trans
    (root_sum_le fun _ hj => hg _ (mem_filter.mp hj).1)

variable {ι : Type*} {A : Finset ι} {p x : ι → ℝ}

private theorem mixing (hp : ∀ w ∈ A, 0 ≤ p w) (hp' : 0 < ∑ w ∈ A, p w)
    (hx : ∀ w ∈ A, 0 ≤ x w) :
    root (∑ w ∈ A, p w) * (∑ w ∈ A, (p w / ∑ a ∈ A, p a) * root (x w)) ≤
      root (∑ w ∈ A, p w * x w) := by
  let m := ∑ w ∈ A, p w
  let u := fun w => p w / m
  have hu : ∀ w ∈ A, 0 ≤ u w := fun w hw => div_nonneg (hp w hw) hp'.le
  have ht : ∑ w ∈ A, u w = 1 := by
    simp only [u, div_eq_mul_inv, ← sum_mul]
    exact mul_inv_cancel₀ hp'.ne'
  have hj := (Real.concaveOn_rpow (p:=(17:ℝ)⁻¹) (by norm_num) (by norm_num)).le_map_sum
    (p:=x) hu ht (fun w hw => hx w hw)
  simp only [smul_eq_mul] at hj
  refine (mul_le_mul_of_nonneg_left hj (root_nonneg hp'.le)).trans_eq ?_
  rw [root, ← Real.mul_rpow hp'.le (sum_nonneg (fun w hw => mul_nonneg (hu w hw) (hx w hw))),
    mul_sum]
  congr 1
  refine sum_congr rfl fun w hw => ?_
  rw [← mul_assoc, show (∑ w ∈ A, p w) * u w = p w from mul_div_cancel₀ _ hp'.ne']

theorem mixture_lower {B : Finset ℕ} {f : ι → ℕ → ℝ} {L : ℝ}
    (hp : ∀ w ∈ A, 0 < p w) (hf : ∀ w ∈ A, ∀ j ∈ B, 0 ≤ f w j)
    (hl : ∀ w ∈ A, L ≤ ∑ j ∈ B, root (f w j)) :
    root (∑ w ∈ A, p w) * L ≤ ∑ j ∈ B, root (∑ w ∈ A, p w * f w j) := by
  rcases A.eq_empty_or_nonempty with he|he
  · simp [he]
  have hpos := sum_pos hp he
  have hun : ∑ w ∈ A, (p w / ∑ a ∈ A, p a) = 1 := by
    simp only [div_eq_mul_inv, ← sum_mul]
    exact mul_inv_cancel₀ hpos.ne'
  have hb : L ≤ ∑ j ∈ B, ∑ w ∈ A, (p w / ∑ a ∈ A, p a) * root (f w j) := by
    rw [sum_comm]
    simp only [← mul_sum]
    conv_lhs => rw [← one_mul L, ← hun, sum_mul]
    exact sum_le_sum fun w hw =>
      mul_le_mul_of_nonneg_left (hl w hw) (div_nonneg (hp w hw).le hpos.le)
  refine (mul_le_mul_of_nonneg_left hb (root_nonneg hpos.le)).trans ?_
  rw [mul_sum]
  exact sum_le_sum fun j hj =>
    mixing (fun w hw => (hp w hw).le) hpos (fun w hw => hf w hw j hj)

end WeightedSpectrum.Four
