import TwoLines.ConformalCoordinates
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# At least one branch fails to scale pairwise distances

The radial restriction of a distance similarity is linear. Its
derivative at the origin therefore gives its affine formula on U.
-/

namespace TwoLines

noncomputable section

open Set Filter Topology

def SimilarityOnSquare (g : ℂ → ℂ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ x ∈ U, ∀ y ∈ U, dist (g x) (g y) = c * dist x y

set_option backward.isDefEq.respectTransparency false in
theorem radial_equality {a b : ℂ} {t : ℝ} (ht : 0 ≤ t)
    (h₁ : ‖a‖ = t * ‖b‖) (h₂ : ‖a-b‖ = (1-t) * ‖b‖) : a = t • b := by
  have h := norm_sub_sq_real a b
  rw [h₁, h₂] at h
  have hz : ‖a - t • b‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul_of_nonneg ht, h₁]
    linear_combination -t * h
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))

set_option backward.isDefEq.respectTransparency false in
theorem SimilarityOnSquare.radial {g : ℂ → ℂ} (hg : SimilarityOnSquare g)
    {z : ℂ} (hz : z ∈ U) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    g (t • z) - g 0 = t • (g z - g 0) := by
  obtain ⟨c, -, hc⟩ := hg
  have h₀ := hc z hz 0 zero_mem_U
  have h₁ := hc (t • z) (convex_U.smul_mem_of_zero_mem zero_mem_U hz ht) 0 zero_mem_U
  have h₂ := hc z hz (t • z) (convex_U.smul_mem_of_zero_mem zero_mem_U hz ht)
  rw [dist_eq_norm, dist_zero_right] at h₀
  rw [dist_eq_norm, dist_zero_right, norm_smul_of_nonneg ht.1] at h₁
  rw [dist_eq_norm, dist_eq_norm] at h₂
  have hd : z - t • z = (1-t) • z := by rw [sub_smul, one_smul]
  rw [hd, norm_smul_of_nonneg (sub_nonneg.mpr ht.2)] at h₂
  apply radial_equality ht.1
  · rw [h₀, h₁]
    ring
  · rw [sub_sub_sub_cancel_right, norm_sub_rev, h₀, h₂]
    ring

set_option backward.isDefEq.respectTransparency false in
theorem SimilarityOnSquare.affine {g : ℂ → ℂ} (hg : SimilarityOnSquare g)
    (hc : ConformalAt g 0) :
    ∃ (A : ℂ →L[ℝ] ℂ) (b : ℂ), ∀ z ∈ U, g z = A z + b := by
  obtain ⟨A, hA, -⟩ := hc
  refine ⟨A, g 0, fun z hz => ?_⟩
  have h := (hA.hasLineDerivAt z).tendsto_slope_zero_right
  have he : A z = g z - g 0 := by
    apply tendsto_nhds_unique h
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
    rw [zero_add, hg.radial hz ⟨ht.1.le, ht.2.le⟩, inv_smul_smul₀ ht.1.ne']
  rw [he, sub_add_cancel]

theorem nonsimilarity_branch (N : ℕ) [NeZero N] :
    ∃ i : Letter N, ¬ SimilarityOnSquare (f i) := by
  obtain ⟨i, hi⟩ := totally_nonlinear N id (fun z _ => conformalAt_id z)
  exact ⟨i, fun h => hi (h.affine ((branch_coordinate i).conformal 0 zero_mem_U))⟩

end
end TwoLines
