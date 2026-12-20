import DistinctPressure.PressureRoot

/-! Uniform target selection and the elementary support estimate used
in joining the middle and high precision ranges. -/

noncomputable section
namespace DistinctPressure.Pressure.System
open Finset

variable {α : Type*} [Monoid α] {S : System α} {n : ℕ} {p : α → ℝ}

theorem Target.positive (hp : S.Target n p) {x : α} (hx : x ∈ S.maps n) : 0 < p x :=
  (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).trans_le (hp.mass x hx)

theorem Target.entropy_upper (hp : S.Target n p) :
    entropy (S.maps n) p ≤ bits S.letters.card * n := by
  have h := gain_le (S.maps_nonempty n) (fun _ h => S.scale_pos h)
    (fun _ h => (hp.positive h).le) hp.total 0
  rw [zero_mul, sub_zero] at h
  exact h.trans ((S.bits_Z_upper le_rfl n).trans_eq (mul_comm _ _))

variable (S)

/-- This law is fixed on every level before the subsequence of good
packet lengths is known. The zeroth level consists of the identity. -/
def law (D : ℝ) (n : ℕ) := gibbs (S.maps n) S.scale D

theorem law_admissible {D : ℝ} (hD : 0 ≤ D) (hD1 : D ≤ 1) (n : ℕ) :
    S.Target n (S.law D n) := S.gibbs_target hD hD1 n

theorem law_gain {D : ℝ} (hD : 0 ≤ D) {n : ℕ} (hn : 0 < n) :
    S.pressure D * n ≤ entropy (S.maps n) (S.law D n) -
       D * meanLoss (S.maps n) (S.law D n) S.scale := by
  exact (S.pressure_le_level hD hn).trans_eq
    (gibbs_gain (S.maps_nonempty n) (fun _ h => S.scale_pos h) D).symm

/-- The positive gain per original letter and the minimum mass exponent
are both independent of the chosen level. -/
theorem positive_excess {s₀ D : ℝ} (hroot : S.pressure s₀ = 0)
    (hD : 0 ≤ D) (hD1 : D ≤ 1) (hlt : D < s₀) :
    ∃ g : ℝ, 0 < g ∧ ∃ p : ℕ → α → ℝ,
      (∀ n, S.Target n (p n)) ∧
      ∀ n : ℕ, 0 < n →
        g * n ≤ entropy (S.maps n) (p n) - D * meanLoss (S.maps n) (p n) S.scale :=
  ⟨S.pressure D, S.pressure_pos_below hroot hD hlt, S.law D,
    S.law_admissible hD hD1, fun _ hn => S.law_gain hD hn⟩

end DistinctPressure.Pressure.System
