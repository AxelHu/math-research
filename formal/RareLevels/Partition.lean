import RareLevels.Charge
import RareLevels.Holder

/-! Integrate the residual term over an arbitrary finite measurable
partition. Both the coefficients and the expected direction can depend
on the region. -/

noncomputable section
namespace RareLevels
open MeasureTheory Finset

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {J K : Type*} [Fintype J] [Fintype K]
variable {p q A : ℝ} {r : Ω → K} {Y : J → Ω → ℝ}

def regionMean (μ : Measure Ω) (r : Ω → K) (Y : J → Ω → ℝ) (c : K) (j : J) :=
  ∫ ω, masked r c (Y j) ω ∂μ

def regionSum (p : ℝ) (μ : Measure Ω) (r : Ω → K) (Y : J → Ω → ℝ) :=
  ∑ c, norm p (regionMean μ r Y c)

omit [Fintype J] [Fintype K] in
theorem regionMean_nonneg (μ : Measure Ω) (r : Ω → K)
    (hy : ∀ j ω, 0 ≤ Y j ω) (c : K) (j : J) :
    0 ≤ regionMean μ r Y c j := integral_nonneg (masked_nonneg r c (hy j))

theorem regionSum_nonneg (p : ℝ) (μ : Measure Ω) (r : Ω → K)
    (hy : ∀ j ω, 0 ≤ Y j ω) :
    0 ≤ regionSum p μ r Y :=
  sum_nonneg fun c _ => norm_nonneg p (regionMean_nonneg μ r hy c)

theorem partition_bound (hpq : p.HolderConjugate q)
    (hr : ∀ c, MeasurableSet {ω | r ω = c})
    (hy : ∀ j ω, 0 ≤ Y j ω) (hY : ∀ j, Integrable (Y j) μ)
    {b : K → J → ℝ} (hb : ∀ c j, 0 ≤ b c j)
    (hB : ∀ c, ∑ j, b c j ^ q ≤ 1-A^q) :
    Below μ (fun ω => ∑ j, b (r ω) j * Y j ω)
      ((1-A^q)^(1/q) * regionSum p μ r Y) := by
  have h₁ (c : K) (j : J) : Integrable (masked r c (Y j)) μ :=
    (hY j).indicator (hr c)
  have h₂ := Below.all (fun c => Below.all
    (fun j => (Below.exact (h₁ c j)).scale (hb c j)))
  have h₃ := h₂.relax (dots_bound hpq hb (regionMean_nonneg μ r hy) hB)
  have he : (fun ω => ∑ c, ∑ j, b c j * masked r c (Y j) ω) =
      (fun ω => ∑ j, b (r ω) j * Y j ω) := by
    funext ω
    rw [sum_comm]
    exact sum_congr rfl fun j _ => masked_sum r (fun c => b c j) (Y j) ω
  rw [he] at h₃
  exact h₃

end RareLevels
