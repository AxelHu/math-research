import FlatEndpoints.LogSum
import FlatEndpoints.Samples

/-! An arc gap forces positive lower density of zeros in the other factor. -/

noncomputable section

open Real Filter Topology Set MeasureTheory Metric

namespace FlatEndpoints

open scoped Classical

def zeroCount (g : ℕ → ℂ) (N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter fun n ↦ g n = 0).card

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : ℕ → ℂ} {a : ℝ}

theorem density_finite (ha : 0 < a) (ha' : a ≤ 1)
    (hs : ∀ᵐ x ∂μ, 2 * |x| ≤ 1 - a)
    (hprod : ∀ n : ℕ, 0 < n → g n * transform μ n = 0)
    {N : ℕ} (hN : 1 ≤ N) :
    3 / 4 * a * N - 1 - log N ≤ zeroCount g N * log (4 / a) := by
  let S := Finset.Icc 1 N
  let Z := S.filter (fun n ↦ g n = 0)
  let H := S.filter (fun n ↦ ¬ g n = 0)
  have hp : 0 < (N : ℝ) := by exact_mod_cast hN
  have hZ : ∀ n ∈ Z, 0 < n :=
    fun _ hn ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
  have hH : ∀ n ∈ H, 0 < n ∧ (n : ℝ) ≤ N ∧ transform μ n = 0 := by
    intro n hn
    obtain ⟨hm, hg⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn0, hnN⟩ := Finset.mem_Icc.mp hm
    exact ⟨hn0, Nat.cast_le.mpr hnN, (mul_eq_zero.mp (hprod n hn0)).resolve_left hg⟩
  have h1 := log_budget Z hZ hp (show 0 < a / 4 by positivity)
  rw [show 1 / (a / 4) = 4 / a by field_simp] at h1
  have h2 := sample_zeros (sub_nonneg.mpr ha') hs hp H hH
  have he : ∑ n ∈ Z, log ((N : ℝ) / n) + ∑ n ∈ H, log ((N : ℝ) / n) =
      ∑ n ∈ S, log ((N : ℝ) / n) :=
    Finset.sum_filter_add_sum_filter_not S (fun n ↦ g n = 0) _
  change 3 / 4 * a * N - 1 - log N ≤ (Z.card : ℝ) * log (4 / a)
  linarith only [he, h1, h2, log_total hN]

theorem density_bound (ha : 0 < a) (ha' : a ≤ 1)
    (hs : ∀ᵐ x ∂μ, 2 * |x| ≤ 1 - a)
    (hprod : ∀ n : ℕ, 0 < n → g n * transform μ n = 0)
    {N : ℕ} (hN : 1 ≤ N) (hlarge : 1 + log N ≤ a * N / 2) :
    a / (4 * log (4 / a)) * N ≤ (zeroCount g N : ℝ) := by
  have hlog := log_pos ((one_lt_div ha).mpr (show a < 4 by linarith))
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith only [density_finite ha ha' hs hprod hN, hlarge]

end FlatEndpoints
