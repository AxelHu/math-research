import AtomPerturbations.PowerEquation
import AtomPerturbations.BoundaryTest

/-!
The scalar coefficient hₙ of M(-2x) supplies the previously unspecified
higher diagonal in the boundary test.  At the next shape order the
zero-mass correction is strictly positive.  We characterize cancellation
of these two leading terms at any prescribed positive scale constant.
-/
noncomputable section
namespace AtomPerturbations.Power

def leading (n : ℕ) : ℝ :=
  (scalar (n + 2) : ℝ) / (2 ^ n * (n + 1 : ℝ))

theorem leading_ne_zero (n : ℕ) : leading n ≠ 0 := by
  have hs : (scalar (n + 2) : ℝ) ≠ 0 := by exact_mod_cast scalar_ne_zero n
  exact div_ne_zero hs (by positivity)

theorem boundary_test (lower : ℕ → (ℕ → ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ)
    {x y : Shape 1} (hq : 0 < x.tail.total) (h : ¬x.Matches y) :
    ∃ n, FirstDifference 1 x.boundaryData y.boundaryData n ∧
      FirstDifference 1 (readout (Shape.boundaryTest leading) lower x.boundaryData)
        (readout (Shape.boundaryTest leading) lower y.boundaryData) n :=
  Shape.boundary_separation (fun n _ => leading_ne_zero n) lower hq h

private def productFive (n : ℕ) : ℝ :=
  (n + 1 : ℝ) * (n + 2 : ℝ) * (n + 3 : ℝ) * (n + 4 : ℝ) * (n + 5 : ℝ)

def correction (n : ℕ) (u q : ℝ) : ℝ :=
  5 * u / (24 * (n + 1 : ℝ)) + 18 * q / productFive n

theorem correction_pos (n : ℕ) {u q : ℝ} (hu : 0 ≤ u) (hq : 0 < q) :
    0 < correction n u q := by
  unfold correction productFive
  positivity

/-- Algebraic cancellation of the two leading terms. Applied for n ≥ 3
at exponent 1/(n-2), before realizing the total by two distinct tails. -/
theorem cancellation_iff (n : ℕ) {κ : ℝ} (hk : 0 < κ) :
    (∃ u q : ℝ, 0 ≤ u ∧ 0 < q ∧
      leading n * κ ^ (n - 2) + correction n u q = 0) ↔
      scalar (n + 2) < 0 := by
  have hd : 0 < (2 : ℝ) ^ n * (n + 1 : ℝ) := by positivity
  have he : leading n < 0 ↔ scalar (n + 2) < 0 := by
    unfold leading
    rw [div_lt_iff₀ hd, zero_mul]
    norm_cast
  have hp : 0 < productFive n := by unfold productFive; positivity
  have hκ : 0 < κ ^ (n - 2) := pow_pos hk _
  rw [← he]
  constructor
  · rintro ⟨u, q, hu, hq, h⟩
    by_contra! hge
    exact (add_pos_of_nonneg_of_pos (mul_nonneg hge hκ.le) (correction_pos n hu hq)).ne' h
  intro hneg
  refine ⟨0, -leading n * κ ^ (n - 2) * productFive n / 18, le_rfl, ?_, ?_⟩
  · exact div_pos (mul_pos (mul_pos (neg_pos.mpr hneg) hκ) hp) (by norm_num)
  unfold correction
  rw [mul_zero, zero_div, zero_add]
  field_simp
  ring

end AtomPerturbations.Power
