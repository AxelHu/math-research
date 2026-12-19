import AnalyticSpectrum.Entropy

/-! The tilted law on occupied cells. The gap identity here is valid for
every real order, including zero, since the reference masses are positive. -/

noncomputable section

namespace AnalyticSpectrum

open Finset Real

variable {J : Type*} [Fintype J]

def powerSum (H : J → ℝ) (q : ℝ) : ℝ := ∑ j, H j ^ q

def tilt (H : J → ℝ) (q : ℝ) (j : J) : ℝ := H j ^ q / powerSum H q

theorem powerSum_zero (H : J → ℝ) : powerSum H 0 = Fintype.card J := by
  simp [powerSum]

theorem tilt_zero (H : J → ℝ) (j : J) : tilt H 0 j = 1 / (Fintype.card J : ℝ) := by
  rw [tilt, Real.rpow_zero, powerSum_zero]

variable [Nonempty J] {A H : J → ℝ}

theorem powerSum_pos (hH : ∀ j, 0 < H j) (q : ℝ) : 0 < powerSum H q :=
  sum_pos (fun j _ => rpow_pos_of_pos (hH j) q) univ_nonempty

theorem tilt_pos (hH : ∀ j, 0 < H j) (q : ℝ) (j : J) : 0 < tilt H q j :=
  div_pos (rpow_pos_of_pos (hH j) q) (powerSum_pos hH q)

theorem tilt_law (hH : ∀ j, 0 < H j) (q : ℝ) : IsLaw (tilt H q) := by
  refine ⟨fun j => (tilt_pos hH q j).le, ?_⟩
  simp_rw [tilt, div_eq_mul_inv, ← sum_mul]
  exact mul_inv_cancel₀ (powerSum_pos hH q).ne'

theorem log_tilt (hH : ∀ j, 0 < H j) (q : ℝ) (j : J) :
    log (tilt H q j) = q * log (H j) - log (powerSum H q) := by
  rw [tilt, log_div (rpow_pos_of_pos (hH j) q).ne' (powerSum_pos hH q).ne',
    log_rpow (hH j)]

theorem tilt_gap (hA : IsLaw A) (hH : ∀ j, 0 < H j) (q : ℝ) :
    log (powerSum H q) - ((1 - q) * Shannon A - q * KL A H) =
      KL A (tilt H q) := by
  have hsum : ∑ j, A j * log (tilt H q j) =
      q * (∑ j, A j * log (H j)) - log (powerSum H q) := by
    calc
      _ = ∑ j, (q * (A j * log (H j)) - A j * log (powerSum H q)) := by
        apply sum_congr rfl
        intro j _
        rw [log_tilt hH]
        ring
      _ = _ := by
        rw [sum_sub_distrib, ← mul_sum, ← sum_mul, hA.total, one_mul]
  rw [KL_expand A hH, KL_expand A (tilt_pos hH q), hsum]
  ring

theorem tilt_optimal (hA : IsLaw A) (hH : ∀ j, 0 < H j) (q : ℝ) :
    (1 - q) * Shannon A - q * KL A H ≤ log (powerSum H q) := by
  rw [← sub_nonneg, tilt_gap hA hH]
  exact KL_nonneg hA (tilt_law hH q) (fun j _ => tilt_pos hH q j)

theorem tilt_eq_iff (hA : IsLaw A) (hH : ∀ j, 0 < H j) (q : ℝ) :
    (1 - q) * Shannon A - q * KL A H = log (powerSum H q) ↔ A = tilt H q := by
  rw [eq_comm, ← sub_eq_zero, tilt_gap hA hH]
  exact KL_eq_zero_iff hA (tilt_law hH q) (fun j _ => tilt_pos hH q j)

end AnalyticSpectrum
