import RealMultipliers.Coordinates
import Mathlib.Tactic.GCongr

/-! One compact set and a common comparison radius for all exterior words
and for the inverse coordinate. -/
noncomputable section
open Set Metric
namespace RealMultipliers

variable {ι : Type*} {Ω U K : Set ℂ} {φ ψ : ι → ℂ → ℂ} {h k : ℂ → ℂ}
  {x : ℂ} {d B : ℝ}

structure Bounds (U : Set ℂ) (ψ : ι → ℂ → ℂ) (k : ℂ → ℂ)
    (x : ℂ) (K : Set ℂ) (d B : ℝ) : Prop where
  inside : K ⊆ U
  pos : 0 < d
  large : 1 ≤ B
  hit : ∀ w : List ι, ∀ z, dist z x ≤ d → word ψ w z ∈ K
  lipschitz : ∀ w : List ι, ∀ y, dist y x ≤ d → ∀ z, dist z x ≤ d →
    dist (word ψ w y) (word ψ w z) ≤ B * dist y z
  compare : ∀ w : List ι, ∀ z ∈ K, ∀ y, dist y z ≤ d →
    ‖deriv (word ψ w) y / deriv (word ψ w) z - 1‖ ≤ B * dist y z
  inverse : ∀ z ∈ K, ∀ y, dist y z ≤ d →
    ‖deriv k y / deriv k z - 1‖ ≤ B * dist y z

theorem Chart.bounds [Finite ι] (C : Chart Ω U h k) (F : Family U ψ) (hx : x ∈ U) :
    ∃ (K : Set ℂ) (d B : ℝ), Bounds U ψ k x K d B := by
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (C.target.mem_nhds hx)
  let K := closedBall x r ∪ core U ψ
  have hc : IsCompact K := (isCompact_closedBall x r).union F.core_compact
  have hK : K ⊆ U := union_subset hsub F.core_subset
  obtain ⟨η, L, hη, _, hL⟩ := F.relative_derivatives hc hK
  obtain ⟨τ, R, hτ, _, hR⟩ := C.inverse_comparison hc hK
  obtain ⟨q, hq, hq1, _, hdecay⟩ := F.uniform_decay
  obtain ⟨M, hM, hM'⟩ := hdecay K hK hc
  let d := min r (min η τ)
  let B := max (max L R) (max M 1)
  have hd : 0 < d := by unfold d; positivity
  have hd₁ : d ≤ r := min_le_left _ _
  have hd₂ : d ≤ η := (min_le_right _ _).trans (min_le_left _ _)
  have hd₃ : d ≤ τ := (min_le_right _ _).trans (min_le_right _ _)
  have hB₁ : L ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have hB₂ : R ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  have hB₃ : M ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hball : closedBall x d ⊆ K :=
    (closedBall_subset_closedBall hd₁).trans subset_union_left
  refine ⟨K, d, B, hK, hd, (le_max_right _ _).trans (le_max_right _ _), ?_, ?_, ?_, ?_⟩
  · intro w z hz
    by_cases hw : w = []
    · subst w; exact hball hz
    · exact Or.inr (F.maps_core ⟨w, hw, rfl⟩ (hK (hball hz)))
  · intro w y hy z hz
    rw [dist_eq_norm, dist_eq_norm]
    apply (convex_closedBall x d).norm_image_sub_le_of_norm_deriv_le
      (fun t ht => (F.hol w _ (hK (hball ht))).differentiableAt) _ hz hy
    intro t ht
    apply (hM' w t (hball ht)).trans
    exact (mul_le_of_le_one_right hM.le (pow_le_one₀ hq.le hq1.le)).trans hB₃
  · intro w z hz y hy
    exact (hL w z hz y (hy.trans hd₂)).trans
      (mul_le_mul_of_nonneg_right hB₁ dist_nonneg)
  · intro z hz y hy
    exact (hR z hz y (hy.trans hd₃)).trans
      (mul_le_mul_of_nonneg_right hB₂ dist_nonneg)

def errorScale (B : ℝ) : ℝ := 2 * B ^ 2

namespace Bounds
variable (H : Bounds U ψ k x K d B)
include H

theorem scale_bounds :
    0 < errorScale B ∧ 1 ≤ errorScale B ∧ 2 * B ≤ errorScale B := by
  have h := H.large
  unfold errorScale
  constructor
  · nlinarith
  · constructor <;> nlinarith

theorem small {ε : ℝ} (hε : 0 ≤ ε) (ht : ε ≤ min d 1 / errorScale B) :
    ε ≤ d ∧ 2 * ε ≤ d ∧ 2 * B * ε ≤ d ∧ errorScale B * ε ≤ 1 := by
  have he := (le_div_iff₀ H.scale_bounds.1).mp ht
  rw [mul_comm] at he
  have hsd := he.trans (min_le_left _ _)
  have hb := (mul_le_mul_of_nonneg_right H.scale_bounds.2.2 hε).trans hsd
  have ht' := (mul_le_mul_of_nonneg_right (show 2 ≤ 2 * B by linarith [H.large]) hε).trans hb
  exact ⟨by linarith, ht', hb, he.trans (min_le_right _ _)⟩

theorem outputs {ε : ℝ} (hε : 0 ≤ ε) (ht : ε ≤ min d 1 / errorScale B)
    (w : List ι) {y z : ℂ} (hy : dist y x ≤ ε) (hz : dist z x ≤ ε) :
    word ψ w z ∈ K ∧ dist (word ψ w y) (word ψ w z) ≤ 2 * B * ε := by
  have hd := (H.small hε ht).1
  have hyz : dist y z ≤ 2 * ε := by linarith [dist_triangle_right y z x]
  refine ⟨H.hit w z (hz.trans hd), ?_⟩
  apply (H.lipschitz w _ (hy.trans hd) _ (hz.trans hd)).trans
  rw [show 2 * B * ε = B * (2 * ε) by ring]
  exact mul_le_mul_of_nonneg_left hyz (by linarith [H.large])

theorem compare_scale {ε : ℝ} (hε : 0 ≤ ε) (ht : ε ≤ min d 1 / errorScale B)
    (w : List ι) {y z : ℂ} (hz : z ∈ K) (hy : dist y z ≤ 2 * B * ε) :
    ‖deriv (word ψ w) y / deriv (word ψ w) z - 1‖ ≤ errorScale B * ε := by
  apply (H.compare w _ hz _ (hy.trans (H.small hε ht).2.2.1)).trans
  exact (mul_le_mul_of_nonneg_left hy (show 0 ≤ B by linarith [H.large])).trans_eq
    (by unfold errorScale; ring)

theorem inverse_scale {ε : ℝ} (hε : 0 ≤ ε) (ht : ε ≤ min d 1 / errorScale B)
    {y z : ℂ} (hz : z ∈ K) (hy : dist y z ≤ 2 * B * ε) :
    ‖deriv k y / deriv k z - 1‖ ≤ errorScale B * ε := by
  apply (H.inverse _ hz _ (hy.trans (H.small hε ht).2.2.1)).trans
  exact (mul_le_mul_of_nonneg_left hy (show 0 ≤ B by linarith [H.large])).trans_eq
    (by unfold errorScale; ring)

end Bounds
end RealMultipliers
