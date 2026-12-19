import AnalyticSpectrum.Variational

/-! The finite variational formula on the scales of pressure and Rényi
entropy. The label type indexes the occupied cells. -/

noncomputable section

namespace AnalyticSpectrum

open Finset Real

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Formula for orders below one. The order-one entropy is Shannon. -/
def renyi (H : J → ℝ) (q : ℝ) : ℝ := log (powerSum H q) / (1 - q)

theorem renyi_zero (H : J → ℝ) : renyi H 0 = log (Fintype.card J : ℝ) := by
  rw [renyi, powerSum_zero, sub_zero, div_one]

variable [DecidableEq J] [Nonempty J] {g : I → J} {p : I → ℝ} {q : ℝ}

theorem pressure_max (hp : ∀ i, 0 < p i) (hH : ∀ j, 0 < cell g p j) (hq : 0 ≤ q) :
    IsGreatest {x : ℝ | ∃ a : I → ℝ, IsLaw a ∧
      x = (1 - q) * Shannon (cell g a) - q * KL a p} (log (∑ j, cell g p j ^ q)) := by
  constructor
  · exact ⟨rowTilt g p q, rowTilt_law hp hH q, (rowTilt_attains hp hH hq).symm⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact variational_le ha hp hH hq

theorem renyi_max (hp : ∀ i, 0 < p i) (hH : ∀ j, 0 < cell g p j)
    (hq : 0 ≤ q) (hq' : q < 1) :
    IsGreatest {x : ℝ | ∃ a : I → ℝ, IsLaw a ∧
      x = Shannon (cell g a) - q / (1 - q) * KL a p} (renyi (cell g p) q) := by
  have hd := sub_pos.mpr hq'
  have step (a : I → ℝ) :
      ((1 - q) * Shannon (cell g a) - q * KL a p) / (1 - q) =
        Shannon (cell g a) - q / (1 - q) * KL a p := by
    rw [sub_div, mul_comm (1 - q), mul_div_cancel_right₀ _ hd.ne', div_mul_eq_mul_div]
  constructor
  · refine ⟨rowTilt g p q, rowTilt_law hp hH q, ?_⟩
    rw [← step, rowTilt_attains hp hH hq, renyi]
  · rintro _ ⟨a, ha, rfl⟩
    rw [← step, renyi]
    exact (div_le_div_iff_of_pos_right hd).mpr (variational_le ha hp hH hq)

end AnalyticSpectrum
