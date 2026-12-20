import ChainOptima.ParetoCover
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A single finite set contains the positive cores of all maximizers
for every nonnegative combination, including the boundary of the cone. -/

noncomputable section
namespace ChainOptima

open scoped Classical

variable {α ι : Type*} [Fintype ι] {W : ι → α → ℝ} {a : ι → ℝ}
    {P : Set (Finset α)} {n : ℕ} {U T : Finset α}

def combination (W : ι → α → ℝ) (a : ι → ℝ) (x : α) := ∑ i, a i * W i x

theorem combination_sum (W : ι → α → ℝ) (a : ι → ℝ) (T : Finset α) :
    (∑ x ∈ T, combination W a x) = ∑ i, a i * (∑ x ∈ T, W i x) := by
  simp only [combination, Finset.mul_sum]
  exact Finset.sum_comm

theorem combination_mono (ha : ∀ i, 0 ≤ a i)
    (h : ∀ i, (∑ x ∈ U, W i x) ≤ ∑ x ∈ T, W i x) :
    (∑ x ∈ U, combination W a x) ≤ ∑ x ∈ T, combination W a x := by
  rw [combination_sum,combination_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (ha i)

theorem combination_active (ha : ∀ i, 0 ≤ a i)
    (h : ∀ i, (∑ x ∈ U, W i x) ≤ ∑ x ∈ T, W i x)
    (he : (∑ x ∈ T, combination W a x) ≤ ∑ x ∈ U, combination W a x)
    {i : ι} (hi : 0 < a i) : (∑ x ∈ U, W i x) = ∑ x ∈ T, W i x := by
  apply le_antisymm (h i)
  by_contra! hlt
  rw [combination_sum, combination_sum] at he
  exact he.not_gt (Finset.sum_lt_sum
    (fun j _ => mul_le_mul_of_nonneg_left (h j) (ha j))
    ⟨i,Finset.mem_univ _,mul_lt_mul_of_pos_left hlt hi⟩)

theorem combination_active_at (ha : ∀ i, 0 ≤ a i) {x : α} (hx : 0 < combination W a x) :
    ∃ i, 0 < a i ∧ 0 < W i x := by
  by_contra! hn
  apply hx.not_ge
  exact Finset.sum_nonpos fun i _ => by
    rcases (ha i).eq_or_lt with h|h
    · rw [← h,zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos h.le (hn i h)

theorem all_max_points (hW : ∀ i, FiniteUpper (W i)) (h0 : ∀ i x, 0 ≤ W i x)
    (hn : ∀ T ∈ P, T.card ≤ n)
    (hd : ∀ T ∈ P, ∀ U ⊆ T, U ∈ P) :
    ∃ F : Finset α, ∀ a : ι → ℝ, (∀ i, 0 ≤ a i) →
      ∀ U ∈ P, (∀ T ∈ P, (∑ x ∈ T, combination W a x) ≤ ∑ x ∈ U, combination W a x) →
      positiveCore (combination W a) U ⊆ F := by
  obtain ⟨G,hG,h⟩ := pareto_cover hW h0 hn hd
  have hf := G.finite_toSet.biUnion (fun T _ =>
    Set.finite_iUnion fun i => (hW i).possible_points (h0 i) n (∑ x ∈ T, W i x))
  refine ⟨hf.toFinset,?_⟩
  intro a ha U hU hmax x hx
  obtain ⟨hxu,hxp⟩ := Finset.mem_filter.mp hx
  obtain ⟨i,hi,hx'⟩ := combination_active_at ha hxp
  obtain ⟨T,hT,ht⟩ := h U hU
  have he := combination_active ha ht (hmax T (hG T hT).1) hi
  exact hf.mem_toFinset.mpr (Set.mem_iUnion₂.mpr ⟨T,hT,
    Set.mem_iUnion.mpr ⟨i,U,hn U hU,he,hxu,hx'⟩⟩)

end ChainOptima
