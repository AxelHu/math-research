import TwoLines.Gaps

/-!
# Full support on a line versus positive mass on a line

The support is contained in no proper real affine subspace. The two
horizontal levels individually have mass one half.
-/

namespace TwoLines

noncomputable section

open Set MeasureTheory
open scoped ENNReal RealInnerProductSpace

def NoAffineCarrier (μ : Measure ℂ) : Prop :=
  ∀ L : AffineSubspace ℝ ℂ, L ≠ ⊤ → ¬ ∀ᵐ z ∂μ, z ∈ L

def NoCircleCarrier (μ : Measure ℂ) : Prop :=
  ∀ c : ℂ, ∀ r : ℝ, ¬ ∀ᵐ z ∂μ, dist z c = r

theorem affinePair_proper (p q : ℂ) : affineSpan ℝ ({p,q} : Set ℂ) ≠ ⊤ := by
  intro h
  have hi : (affineSpan ℝ ({p,q} : Set ℂ)).direction = ⊤ := by
    rw [h, AffineSubspace.direction_top]
  rw [direction_affineSpan, vectorSpan_pair] at hi
  have hb : Module.finrank ℝ (Submodule.span ℝ ({p -ᵥ q} : Set ℂ)) ≤ 1 := by
    simpa using finrank_span_le_card (R := ℝ) ({p -ᵥ q} : Set ℂ)
  rw [hi, finrank_top, Complex.finrank_real_complex] at hb
  exact absurd hb (by decide)

theorem NoAffineCarrier.no_line {μ : Measure ℂ} (h : NoAffineCarrier μ) (p q : ℂ) :
    ¬ ∀ᵐ z ∂μ, z ∈ affineSpan ℝ ({p,q} : Set ℂ) :=
  h _ (affinePair_proper p q)

theorem noAffineCarrier_of_span {μ : Measure ℂ} (h : affineSpan ℝ μ.support = ⊤) :
    NoAffineCarrier μ := by
  intro L hL hμ
  apply hL
  rw [eq_top_iff, ← h, affineSpan_le]
  exact Measure.support_subset_of_isClosed L.closed_of_finiteDimensional hμ

def OrthogonalCoordinate (p : ℂ → ℝ) : Prop :=
  ∃ e : ℂ, ‖e‖ = 1 ∧ ∀ z, p z = ⟪e, z⟫

theorem im_orthogonal : OrthogonalCoordinate Complex.im := by
  refine ⟨Complex.I, Complex.norm_I, fun z => ?_⟩
  rw [Complex.inner, Complex.conj_I, mul_neg, Complex.neg_re, Complex.mul_I_re, neg_neg]

variable (N : ℕ) [NeZero N]

theorem law_no_affine_carrier : NoAffineCarrier (law N) := by
  apply noAffineCarrier_of_span
  rw [law_support]
  exact full_affine_span (attractor_subset N) (attractor_invEq N) (attractor_nonempty N)

theorem law_no_circle_carrier : NoCircleCarrier (law N) := by
  intro c r h
  have hs : (law N).support ⊆ {z | dist z c = r} :=
    Measure.support_subset_of_isClosed
      (isClosed_eq (continuous_id.dist continuous_const) continuous_const) h
  rw [law_support] at hs
  exact no_circle (attractor_subset N) (attractor_invEq N) (attractor_nonempty N)
    c r (fun z hz => hs hz)

theorem law_height_masses :
    law N {z | z.im = Real.pi/4} = 1/2 ∧ law N {z | z.im = -(Real.pi/4)} = 1/2 := by
  have hp : Real.pi/4 ≠ -(Real.pi/4) := by linarith [Real.pi_pos]
  have h (r : ℝ) : law N {z | z.im = r} = (law N).map Complex.im {r} :=
    (Measure.map_apply Complex.continuous_im.measurable (measurableSet_singleton r)).symm
  rw [h, h, projected_law]
  simp [hp, Ne.symm hp]

end
end TwoLines
