import DependentRotations.WeakCut
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Absorbing the cost of a polylogarithmic net

For a block budget q = b * l we take N = m / q with natural-number
division. The estimates are uniform over every net whose number of factors
per point is at most the given polylogarithm.
-/

noncomputable section
namespace DependentRotations.Mixing
open Filter

theorem block_count {q m : ℕ} (hq : 0 < q) (hm : q ≤ m) :
    0 < m / q ∧ (m:ℝ) / (2 * q) ≤ (↑(m / q) : ℝ) := by
  have hN := Nat.div_pos hm hq
  refine ⟨hN, (div_le_iff₀ (by positivity : (0:ℝ) < 2 * q)).mpr ?_⟩
  have h : m ≤ m / q * (2 * q) := by
    refine (Nat.lt_mul_div_succ m hq).le.trans ?_
    calc
      _ ≤ q * (m / q + m / q) := Nat.mul_le_mul_left _ (Nat.add_le_add_left hN _)
      _ = _ := by ring
  exact_mod_cast h

theorem cutFactor_scale {N M : ℕ} {m Q C c γ : ℝ}
    (hm : 0 < m) (hQ : 0 < Q) (hC : 0 ≤ C) (hγ : 0 < γ)
    (hn : m / Q ≤ N) :
    cutFactor M c (C * (N:ℝ)^(-γ)) ≤
      (2 / Real.sqrt c * Real.sqrt (C * Q^γ)) * M * m^(-(γ / 2)) := by
  have ht := Real.rpow_le_rpow_of_nonpos (div_pos hm hQ) hn (neg_nonpos.mpr hγ.le)
  rw [Real.div_rpow hm.le hQ.le, Real.rpow_neg hQ.le, div_inv_eq_mul] at ht
  have hu : C * (N:ℝ)^(-γ) ≤ C * Q^γ * m^(-γ) := by
    refine (mul_le_mul_of_nonneg_left ht hC).trans_eq ?_
    ring
  refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu)
    (by positivity : 0 ≤ 2 * (M:ℝ) / Real.sqrt c)).trans_eq ?_
  rw [Real.sqrt_mul (by positivity : 0 ≤ C * Q^γ), Real.sqrt_eq_rpow (m^(-γ)),
    ← Real.rpow_mul hm.le, show -γ * (1/2) = -(γ/2) by ring]
  ring

theorem cutFactor_eventually {q : ℕ} (hq : 0 < q) {C γ : ℝ} (hC : 0 ≤ C)
    (hγ : 0 < γ) (c a B : ℝ) :
    ∀ᶠ m : ℕ in atTop, 0 < m / q ∧ (m:ℝ)^(-(γ/4)) ≤ 1/2 ∧
      ∀ M : ℕ, (M:ℝ) ≤ B * Real.log m ^ a →
        cutFactor M c (C * (↑(m / q):ℝ)^(-γ)) ≤ (m:ℝ)^(-(γ/4)) := by
  let K := 2 / Real.sqrt c * Real.sqrt (C * (2 * (q:ℝ))^γ)
  have hK : 0 ≤ K := by unfold K; positivity
  have hγ' : 0 < γ/4 := by positivity
  have ha := ((isLittleO_log_rpow_rpow_atTop a hγ').const_mul_left (K * B)).eventuallyLE
  have hb := (tendsto_rpow_neg_atTop hγ').eventually_le_const (by norm_num : (0:ℝ) < 1/2)
  have ht : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop q, ht.eventually ha, ht.eventually hb] with m hm ha' hb'
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr (hq.trans_le hm)
  obtain ⟨hn, hn'⟩ := block_count hq hm
  refine ⟨hn, hb', ?_⟩
  intro M hM
  have hs : K * (M:ℝ) ≤ (m:ℝ)^(γ/4) := by
    refine (mul_le_mul_of_nonneg_left hM hK).trans ?_
    rw [← mul_assoc]
    simp only [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hm' (γ/4))] at ha'
    exact (le_abs_self _).trans ha'
  refine (cutFactor_scale hm' (by positivity) hC hγ hn').trans ?_
  refine (mul_le_mul_of_nonneg_right hs
    (Real.rpow_nonneg hm'.le (-(γ/2)))).trans_eq ?_
  rw [← Real.rpow_add hm', show γ/4 + -(γ/2) = -(γ/4) by ring]

end DependentRotations.Mixing
