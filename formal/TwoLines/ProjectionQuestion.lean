import TwoLines.DissonanceQuestion

/-!
# Projection and parallel-line interfaces

The single-line interpretation means that one line carries each
entire factor. Positive mass on two parallel lines is a different
condition and occurs in this very example.
-/

namespace TwoLines

noncomputable section

open Set MeasureTheory
open scoped ENNReal Pointwise

def ParallelLineCarriers (μ ν : Measure ℂ) : Prop :=
  ∃ L M : AffineSubspace ℝ ℂ, Module.finrank ℝ L.direction = 1 ∧
    L.direction = M.direction ∧ (∀ᵐ z ∂μ, z ∈ L) ∧ ∀ᵐ z ∂ν, z ∈ M

def ParallelLineCover (K J : Set ℂ) : Prop :=
  ∃ L M : AffineSubspace ℝ ℂ, Module.finrank ℝ L.direction = 1 ∧
    L.direction = M.direction ∧ K ⊆ (L : Set ℂ) ∧ J ⊆ (M : Set ℂ)

theorem line_proper {L : AffineSubspace ℝ ℂ} (h : Module.finrank ℝ L.direction = 1) :
    L ≠ ⊤ := by
  rintro rfl
  rw [AffineSubspace.direction_top, finrank_top, Complex.finrank_real_complex] at h
  exact absurd h (by decide)

theorem NoAffineCarrier.no_parallel {μ : Measure ℂ} (h : NoAffineCarrier μ)
    (ν : Measure ℂ) : ¬ ParallelLineCarriers μ ν := by
  rintro ⟨L, _, hL, _, hμ, _⟩
  exact h L (line_proper hL) hμ

theorem no_parallel_of_span {K : Set ℂ} (h : affineSpan ℝ K = ⊤)
    (J : Set ℂ) : ¬ ParallelLineCover K J := by
  rintro ⟨L, _, hL, _, hK, _⟩
  exact line_proper hL (eq_top_iff.mpr (h.symm.le.trans (affineSpan_le.mpr hK)))

variable (N : ℕ) [NeZero N]

theorem projection_witness :
    SelfConformal (f (N := N)) (law N) ∧
    TotallyNonlinear (f (N := N)) ∧
    (∃ i : Letter N, ¬ SimilarityOnSquare (f i)) ∧
    NoAffineCarrier (law N) ∧ NoCircleCarrier (law N) ∧
    PlanarAttractor (f (N := N)) (attractor N) ∧
    affineSpan ℝ (attractor N) = ⊤ ∧
    (∀ c : ℂ, ∀ r : ℝ, ¬ ∀ z ∈ attractor N, dist z c = r) ∧
    OrthogonalCoordinate Complex.im ∧
    dimLower ((law N).map Complex.im) < min 1 (dimLower (law N)) ∧
    dimH (Complex.im '' attractor N) < min 1 (dimH (attractor N)) := by
  have hK := attractor_subset N
  have hi := attractor_invEq N
  have hn := attractor_nonempty N
  exact ⟨law_selfConformal N, system_totally_nonlinear N, nonsimilarity_branch N,
    law_no_affine_carrier N, law_no_circle_carrier N, planar_attractor N,
    full_affine_span hK hi hn, no_circle hK hi hn, im_orthogonal,
    (dimLower_le_dimUpper _).trans_lt (measure_projection_gap N), set_projection_gap N⟩

theorem self_sum_witness (hN : 563 ≤ N) :
    SelfConformal (f (N := N)) (law N) ∧
    TotallyNonlinear (f (N := N)) ∧
    ExactDimensional (law N) (dimensionRate N) ∧
    PlanarAttractor (f (N := N)) (attractor N) ∧
    ¬ ParallelLineCarriers (law N) (law N) ∧
    ¬ ParallelLineCover (attractor N) (attractor N) ∧
    ¬ DissonanceIdentity (law N) (law N) ∧
    dimH (attractor N + attractor N) < min 2 (dimH (attractor N) + dimH (attractor N)) := by
  have hs := full_affine_span (attractor_subset N) (attractor_invEq N) (attractor_nonempty N)
  exact ⟨law_selfConformal N, system_totally_nonlinear N, law_exact N, planar_attractor N,
    (law_no_affine_carrier N).no_parallel _, no_parallel_of_span hs _,
    ((dimLower_le_dimUpper _).trans_lt (measure_sum_gap N hN)).ne, set_sum_gap N hN⟩

end
end TwoLines
