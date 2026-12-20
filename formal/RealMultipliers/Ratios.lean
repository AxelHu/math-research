import RealMultipliers.Bounds

/-! A quantitative comparison in the linearizing coordinate, uniform in the
common prefix. Either the suffix or inverse chart supplies the last factor. -/
noncomputable section
open Set
namespace RealMultipliers

variable {ι : Type*} {U K : Set ℂ} {ψ : ι → ℂ → ℂ} {k : ℂ → ℂ}
  {u v : List ι} {x ξ : ℂ} {d B ε M : ℝ}

/-- The two inputs of the derivative comparison are independent. -/
structure RowApprox (U : Set ℂ) (ψ : ι → ℂ → ℂ) (x : ℂ)
    (u v : List ι) (ξ : ℂ) (ε : ℝ) : Prop where
  top : ∀ y ∈ U, dist (word ψ u y) x ≤ ε
  bottom : ∀ z ∈ U, dist (word ψ v z) x ≤ ε
  ratio : ∀ y ∈ U, ∀ z ∈ U,
    ‖deriv (word ψ u) y / deriv (word ψ v) z - ξ‖ ≤ ε

def exteriorCost (M B : ℝ) : ℝ := 4 + 3 * M * errorScale B

theorem two_errors {r s t : ℂ} (hr : ‖r - ξ‖ ≤ ε)
    (hs : ‖s - 1‖ ≤ errorScale B * ε) (ht : ‖t - 1‖ ≤ errorScale B * ε)
    (hsmall : errorScale B * ε ≤ 1) (hξ : ‖ξ‖ ≤ M) :
    ‖s * r * t - ξ‖ ≤ exteriorCost M B * ε := by
  have hs' : ‖s‖ ≤ 2 := by linarith [norm_sub_norm_le s 1, norm_one (α := ℂ)]
  have ht' : ‖t‖ ≤ 2 := by linarith [norm_sub_norm_le t 1, norm_one (α := ℂ)]
  have e : s*r*t - ξ = (r-ξ)*s*t + ξ*(s-1)*t + ξ*(t-1) := by ring
  rw [e]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_add_le _ _) le_rfl).trans
  simp only [norm_mul]
  calc
    _ ≤ ε * 2 * 2 + M * (errorScale B * ε) * 2 + M * (errorScale B * ε) := by
      have hε : 0 ≤ ε := (norm_nonneg _).trans hr
      have hM : 0 ≤ M := (norm_nonneg _).trans hξ
      have hE : 0 ≤ errorScale B * ε := (norm_nonneg _).trans hs
      gcongr
    _ = _ := by unfold exteriorCost; ring

theorem Family.append_deriv (F : Family U ψ) (p u : List ι) {z : ℂ} (hz : z ∈ U) :
    deriv (word ψ (p ++ u)) z = deriv (word ψ p) (word ψ u z) * deriv (word ψ u) z := by
  rw [word_append]
  exact ((F.hol p _ (F.maps u hz)).differentiableAt.hasDerivAt.comp z
    (F.hol u _ hz).differentiableAt.hasDerivAt).deriv

theorem Bounds.prefix_ratio (H : Bounds U ψ k x K d B) (F : Family U ψ)
    (A : RowApprox U ψ x u v ξ ε) (hε : 0 ≤ ε) (ht : ε ≤ min d 1 / errorScale B)
    (hξ : ‖ξ‖ ≤ M) (p : List ι) {y z t : ℂ} (hy : y ∈ U) (hz : z ∈ U)
    (herr : ‖t - 1‖ ≤ errorScale B * ε) :
    ‖deriv (word ψ (p ++ u)) y / deriv (word ψ (p ++ v)) z * t - ξ‖ ≤
      exteriorCost M B * ε := by
  have he := A.top y hy
  have he' := A.bottom z hz
  have hS : word ψ v z ∈ K := H.hit [] _ (he'.trans (H.small hε ht).1)
  have hdist : dist (word ψ u y) (word ψ v z) ≤ 2 * B * ε := by
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (show 2 ≤ 2*B by linarith [H.large]) hε)
    linarith [dist_triangle_right (word ψ u y) (word ψ v z) x]
  rw [F.append_deriv _ _ hy, F.append_deriv _ _ hz, mul_div_mul_comm]
  exact two_errors (A.ratio y hy z hz) (H.compare_scale hε ht p hS hdist) herr
    (H.small hε ht).2.2.2 hξ

end RealMultipliers
