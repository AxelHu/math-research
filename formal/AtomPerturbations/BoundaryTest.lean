import AtomPerturbations.Boundary
import AtomPerturbations.Triangular

/-! Passing the first different order through the two-atom data test. -/

noncomputable section
namespace AtomPerturbations.Shape

/-- The three rational first-order rows and, beyond them, one scalar
coefficient per newly visible tail moment. -/
def boundaryTest (a : ℕ → ℝ) (n : ℕ) (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  if n = 1 then boundaryRows v else (a n * v.2.2, 0, 0)

/-- The higher scalar nonvanishing is an explicit hypothesis. The first
matrix and the shift in the tail moments are both verified internally. -/
theorem boundary_separation {a : ℕ → ℝ} (ha : ∀ n, 2 ≤ n → a n ≠ 0)
    (lower : ℕ → (ℕ → ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ)
    {x y : Shape 1} (hq : 0 < x.tail.total) (h : ¬x.Matches y) :
    ∃ n, FirstDifference 1 x.boundaryData y.boundaryData n ∧
      FirstDifference 1 (readout (boundaryTest a) lower x.boundaryData)
        (readout (boundaryTest a) lower y.boundaryData) n := by
  obtain ⟨n, hn, _⟩ := first_boundary_difference hq h
  refine ⟨n, hn, hn.readout lower ?_⟩
  intro he
  apply hn.2.1
  by_cases h₁ : n = 1
  · simp only [boundaryTest, if_pos h₁] at he
    exact boundaryRows_injective he
  · have h₂ := hn.1
    simp only [boundaryTest, if_neg h₁, Prod.mk.injEq, and_true] at he
    have hlast := mul_left_cancel₀ (ha n (by omega)) he
    exact Prod.ext (by simp [boundaryData, h₁])
      (Prod.ext (by simp [boundaryData, h₁]) hlast)

end AtomPerturbations.Shape
