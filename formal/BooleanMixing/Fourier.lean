import BooleanMixing.Integration
import BooleanMixing.Nodes

/-! From the positive normalized cosine expansion to all complex zeros
of the actual Fourier integral. No transform identity is assumed. -/

noncomputable section
namespace BooleanMixing

open Complex

variable {b : ℕ → ℝ} (hb : ∀ i, 0 < b i) (ht : HasSum b 1)

include hb ht

theorem fourier_zero : fourier (density b) 0 = 1 := by
  have h := fourier_sum hb ht 0
  simp only [wave_origin, mul_one] at h
  simpa only [Complex.ofReal_one] using h.unique (Complex.hasSum_ofReal.mpr ht)

theorem fourier_node (z : ℂ) (i : ℕ) (hz : (frequency i : ℂ)^2 = z^2) :
    fourier (density b) z = -(b i : ℂ) / 2 := by
  apply (fourier_sum hb ht z).unique
  have he (j : ℕ) : (b j : ℂ) * waveIntegral j z =
      if j = i then -(b i : ℂ) / 2 else 0 := by
    rw [wave_even_node _ _ z hz]
    split
    · next hj => rw [hj]; ring
    · exact mul_zero _
  simp_rw [he]
  exact hasSum_ite_eq i _

theorem fourier_regular {z : ℂ} (hz : Regular z) :
    fourier (density b) z = prefactor z *
      (lattice b hb ht).complexSeries (z^2) := by
  apply (fourier_sum hb ht z).unique
  have he (i : ℕ) : (b i : ℂ) * waveIntegral i z =
      prefactor z * (lattice b hb ht).cterm i (z^2) := by
    rw [wave_regular hz i]
    simp only [lattice, Spectrum.cterm, Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  simp_rw [he]
  exact ((lattice b hb ht).complex_summable (z^2)).hasSum.mul_left _

def cosineLaw (b : ℕ → ℝ) (hb : ∀ i, 0 < b i) (ht : HasSum b 1) : Representation where
  b := b
  positive := hb
  mass := ht
  transform := fourier (density b)
  at_zero := fourier_zero hb ht
  at_node := fourier_node hb ht
  formula := fourier_regular hb ht

theorem fourier_zeros :
    ∃ ξ : ℕ → ℝ, (∀ n, frequency n < ξ n ∧ ξ n < frequency (n+1)) ∧
      (∀ z : ℂ, fourier (density b) z = 0 ↔ ∃ n, z = (ξ n : ℂ) ∨ z = -(ξ n : ℂ)) ∧
      ∀ z : ℂ, fourier (density b) z = 0 → deriv (fourier (density b)) z ≠ 0 :=
  (cosineLaw b hb ht).zero_set

end BooleanMixing
