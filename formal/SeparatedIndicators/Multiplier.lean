import SeparatedIndicators.Phase

/-!
Exact prefix identities. In the expression for the multiplier,
T = t^i and U = t^(k-i). The second identity isolates the shift
of the peak away from the exact midpoint.
-/

noncomputable section
namespace SeparatedIndicators.Window

theorem level_formula {t Z : ℝ} (ht : 0 < t) (lt : t < 1)
    (hz : 0 < Z) (lz : Z < 1) (e : ℝ) :
    ((1-Z)/(1-t)-e)/((1-Z^2)/(1-t^2)) =
      (1+t)/(1+Z) - e*(1-t^2)/(1-Z^2) := by
  have h₁ := sub_pos.mpr lt
  have h₂ : 0 < 1-t^2 := by nlinarith only [mul_pos h₁ (add_pos zero_lt_one ht)]
  have h₃ : 0 < 1-Z^2 := by
    nlinarith only [mul_pos (sub_pos.mpr lz) (add_pos zero_lt_one hz)]
  field_simp
  ring

theorem multiplier_formula {t T U : ℝ} (ht : 0 < t) (lt : t < 1) (hp : 0 < T)
    (hu : 0 < U) (hz : T*U < 1) (e E : ℝ) :
    (((1+t)/(1+T*U)-E*(1-t^2)/(1-(T*U)^2)) * ((1-T^2)/(1-t^2)) -
      (1-T)/(1-t)+e)/T =
    (1-T)*(1-U)/((1-t)*(1+T*U)) - E/T*((1-T^2)/(1-(T*U)^2)) + e/T := by
  have h₁ := sub_pos.mpr lt
  have h₂ : 0 < 1-t^2 := by nlinarith only [mul_pos h₁ (add_pos zero_lt_one ht)]
  have h₃ : 0 < 1-(T*U)^2 := by
    nlinarith only [mul_pos (sub_pos.mpr hz) (add_pos zero_lt_one (mul_pos hp hu))]
  field_simp
  ring

theorem shifted_peak {g k n : ℝ} (hg : 0 < g) (hk : 0 < k) (hn : 0 < n) (i e : ℝ) :
    g*i*(k-i)/(2*n^2)-e*i/k =
      g*k^2/(8*n^2)-e/2 + e^2*n^2/(2*g*k^2) -
        g/(2*n^2)*(i-k/2+e*n^2/(g*k))^2 := by
  field_simp
  ring

theorem shifted_upper {g k n : ℝ} (hg : 0 < g) (hk : 0 < k) (hn : 0 < n) (i e : ℝ) :
    g*i*(k-i)/(2*n^2)-e*i/k ≤ g*k^2/(8*n^2)-e/2 + e^2*n^2/(2*g*k^2) := by
  rw [shifted_peak hg hk hn]
  exact sub_le_self _ (by positivity)

theorem phase_substitution {r l : ℝ} :
    r + phase (r-l) = l + v^(1+l-r)/(1-v) := by
  unfold phase
  rw [show 1-(r-l) = 1+l-r by ring]
  ring

end SeparatedIndicators.Window
