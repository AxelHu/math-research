import ExposureLength.PriceRank

/-! Each term with positive coefficient in a nonnegative mean
has a signed bound. At contact, all such terms attain the same value. -/

noncomputable section
namespace TangentChains.Deletion

open Reduction
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K C : Set E} {S T : Finset ι} {U D W : Submodule ℝ E}
    {F : ι → E →ₗ[ℝ] ℝ} {h : E →ₗ[ℝ] ℝ} {r : ℕ}
    {p i j : ι} {z : ι → E} {x : E}

variable [Fintype ι] {a : ι → ℝ} {c : ℝ} {R : E → ℝ}

theorem gap_term (ha : a ∈ stdSimplex ℝ ι) (hf : ∀ j, F j x ≤ c) (i : ι) :
    a i * (c - F i x) ≤ c - average F a x := by
  rw [average_error ha]
  exact Finset.single_le_sum
    (fun j _ => mul_nonneg (ha.1 j) (sub_nonneg.mpr (hf j))) (Finset.mem_univ i)

theorem mean_contact (ha : a ∈ stdSimplex ℝ ι) (hf : ∀ j, F j x ≤ c)
    (he : average F a x = c) (hi : 0 < a i) : F i x = c := by
  refine (hf i).eq_of_not_lt fun hlt => ?_
  have h := gap_term ha hf i
  rw [he,sub_self] at h
  exact (mul_pos hi (sub_pos.mpr hlt)).not_ge h

theorem mean_le (ha : a ∈ stdSimplex ℝ ι) (hf : ∀ j, F j x ≤ c) :
    average F a x ≤ c := by
  rw [← sub_nonneg,average_error ha]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (ha.1 j) (sub_nonneg.mpr (hf j))

theorem mean_signed (ha : a ∈ stdSimplex ℝ ι) (hf : ∀ y ∈ K, ∀ j, F j y ≤ R y)
    (hr : ∀ y ∈ K, 0 ≤ R y) (hg : average F a ∈ DualFace K R) (hi : 0 < a i) :
    boundedBy K R (-F i) := by
  refine ⟨(a i)⁻¹,(inv_pos.mpr hi).le,?_⟩
  intro y hy
  rw [LinearMap.neg_apply, le_inv_mul_iff₀ hi]
  linarith only [gap_term ha (hf y hy) i,(hg y hy).1,mul_nonneg hi.le (hr _ hy)]

theorem mean_hull (ha : a ∈ stdSimplex ℝ ι) (F : ι → E →ₗ[ℝ] ℝ) :
    average F a ∈ convexHull ℝ (Set.range F) :=
  (convex_convexHull ℝ _).sum_mem (fun j _ => ha.1 j) ha.2 fun j _ =>
    subset_convexHull ℝ _ (Set.mem_range_self j)

end TangentChains.Deletion
