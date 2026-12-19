import SmoothImages.Transport

noncomputable section

open Real

namespace SmoothImages

variable {ι : Type*} [Fintype ι]

/-- Optimal nonnegative one-sided envelope at a given cost budget. -/
def envelope (V R : ℝ) : ℝ := V - max (√V - √R) 0 ^ 2

variable {V x R : ℝ}

theorem envelope_bound (hV : 0 ≤ V) (hx : 0 ≤ x) (hR : x ≤ R) :
    2 * √(V * x) - x ≤ envelope V R := by
  have h₁ : max (√V - √R) 0 ≤ |√V - √x| := by
    exact max_le ((sub_le_sub_left (sqrt_le_sqrt hR) _).trans (le_abs_self _))
      (abs_nonneg _)
  have h₂ := pow_le_pow_left₀ (le_max_right _ _) h₁ 2
  rw [sq_abs] at h₂
  rw [envelope, sqrt_mul hV]
  nlinarith [sq_sqrt hV, sq_sqrt hx]

theorem envelope_attained (hV : 0 ≤ V) (hR : 0 ≤ R) :
    2 * √(V * min V R) - min V R = envelope V R := by
  have he : √(V * min V R) = √V * √(min V R) := sqrt_mul hV _
  rw [he, envelope]
  rcases le_total V R with h | h
  · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr (sqrt_le_sqrt h))]
    nlinarith [sq_sqrt hV]
  · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr (sqrt_le_sqrt h))]
    nlinarith [sq_sqrt hV, sq_sqrt hR]

theorem envelope_support {u θ : ℝ} (hV : 0 ≤ V) (hR : 0 ≤ R)
    (_hu : 0 ≤ u) (hθ : 0 ≤ θ) (hs : 0 < u + θ) :
    u * envelope V R - θ * R ≤ V * u ^ 2 / (u + θ) := by
  let y := min V R
  have hy : 0 ≤ y := le_min hV hR
  have hmax : u * (2 * √(V * y) - y) - θ * y ≤ V * u ^ 2 / (u + θ) := by
    rw [le_div_iff₀ hs, sqrt_mul hV]
    have ha := sq_nonneg (u * √V - (u + θ) * √y)
    rw [sub_sq, mul_pow, mul_pow, sq_sqrt hV, sq_sqrt hy] at ha
    linarith
  rw [← envelope_attained hV hR]
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_left (min_le_right V R) hθ) _).trans hmax

variable {b p : ι → ℝ}

/-- The finite version of the two-sided stability theorem. -/
theorem entropy_stability (hp : ∀ i, 0 < p i) (hb : ∀ i, 0 ≤ b i)
    (hs : ∑ i, b i = 1) (hc : Concentrated p V) (hV : 0 < V)
    (hR : cost b p ≤ R) :
    -(2 * √(V * R)) - R ≤ entropy b - entropy p ∧
      entropy b - entropy p ≤ envelope V R := by
  obtain ⟨hx, h⟩ := transport hp hb hs hc hV
  have hlo := sqrt_le_sqrt (mul_le_mul_of_nonneg_left hR hV.le)
  have hhi := envelope_bound hV.le hx hR
  exact ⟨by linarith [(abs_le.mp h).1], by linarith [(abs_le.mp h).2]⟩

/-- One penalty for an arbitrary finite list of readings. -/
theorem weighted_stability {u d : ι → ℝ} {θ : ℝ}
    (hV : 0 ≤ V) (hR : 0 ≤ R) (hθ : 0 ≤ θ) (hu : ∀ i, 0 ≤ u i)
    (huθ : 0 < (∑ i, u i) + θ) (hd : ∀ i, d i ≤ envelope V R) :
    ∑ i, u i * d i - θ * R ≤ V * (∑ i, u i) ^ 2 / ((∑ i, u i) + θ) := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_left (hd i) (hu i))
  rw [← Finset.sum_mul] at h
  exact (sub_le_sub h (le_refl (θ * R))).trans
    (envelope_support hV hR (Finset.sum_nonneg fun i _ => hu i) hθ huθ)

end SmoothImages
