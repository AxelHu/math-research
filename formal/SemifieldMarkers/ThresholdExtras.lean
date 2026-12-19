import SemifieldMarkers.ElementaryClosing

namespace SemifieldMarkers.ThresholdExtras

open Filter
open scoped Topology

/-- With a fixed test degree and a power-bounded ambient dimension,
all finite-field inequalities used in the algebraic/chart arguments
follow automatically at large field size. -/
theorem eventually_movement_card (d : ℕ) (hd : 1 ≤ d) (c : ℝ) (hc : c < 1) :
    ∀ᶠ Q : ℝ in atTop, 2 ≤ Q ∧
      ∀ N : ℕ, 1 ≤ N → (N:ℝ) ≤ Q^c →
        (d:ℝ) < Q ∧ ((N+1:ℕ):ℝ) < Q ∧ ((d*(2*N):ℕ):ℝ) < Q := by
  let D : ℝ := 2*((d:ℝ)+1)
  have hlim : Tendsto (fun Q : ℝ => Q^(c-1)) atTop (𝓝 0) := by
    rw [show c-1 = -(1-c) by ring]
    exact tendsto_rpow_neg_atTop (by linarith)
  have hlim' : Tendsto (fun Q : ℝ => D*Q^(c-1)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hlim.const_mul D
  have hEv : ∀ᶠ Q : ℝ in atTop, D*Q^(c-1)<1 :=
    (tendsto_order.mp hlim').2 _ (by norm_num)
  filter_upwards [eventually_ge_atTop (2:ℝ),hEv] with Q hQ hLoss
  have hQ0 : 0 < Q := by linarith
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hBig : D*Q^c < Q := by
    have he : Q^(c-1) = Q^c/Q := by rw [Real.rpow_sub hQ0,Real.rpow_one]
    rw [he,← mul_div_assoc] at hLoss
    exact (div_lt_iff₀ hQ0).mp hLoss |>.trans_eq (one_mul _)
  refine ⟨hQ,?_⟩
  intro N hN hScale
  have hDQN : D*(N:ℝ) < Q := (mul_le_mul_of_nonneg_left hScale hD).trans_lt hBig
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  dsimp only [D] at hDQN
  refine ⟨?_,?_,?_⟩ <;> push_cast <;> nlinarith only [hDQN,hN',hd',mul_nonneg (show 0 ≤ (d:ℝ)-1 by linarith) (show 0 ≤ (N:ℝ)-1 by linarith)]

end SemifieldMarkers.ThresholdExtras
