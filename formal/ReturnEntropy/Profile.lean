import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Two powers for a finite orbit rectangle. The second one controls its boundary. -/
noncomputable section
namespace ReturnEntropy

open Real

def profile (D N σ γ h : ℝ) := D * h^σ + (h/N)^γ

def tailFactor (γ : ℝ) := (2 : ℝ)^γ * (1 - (2 : ℝ)^γ / 2)⁻¹

def shells (M : ℝ → ℝ) (h : ℝ) :=
  ∑' i : ℕ, M (2 * (2 : ℝ)^i * h) / (2 : ℝ)^i

variable {D N σ γ h v : ℝ}

theorem profile_pos (hd : 0 ≤ D) (hn : 0 < N) (hh : 0 < h) :
    0 < profile D N σ γ h := by
  unfold profile
  positivity

theorem profile_scales (hd : 0 ≤ D) (hn : 0 < N) (hsg : σ ≤ γ)
    (hh : 0 < h) (hv : 1 ≤ v) :
    v^σ * profile D N σ γ h ≤ profile D N σ γ (v*h) ∧
    profile D N σ γ (v*h) ≤ v^γ * profile D N σ γ h := by
  have hv0 : 0 ≤ v := by linarith
  have hpow := Real.rpow_le_rpow_of_exponent_le hv hsg
  unfold profile
  rw [mul_div_assoc, Real.mul_rpow hv0 hh.le, Real.mul_rpow hv0 (div_pos hh hn).le]
  constructor
  · linarith [mul_le_mul_of_nonneg_right hpow (by positivity : 0 ≤ (h/N)^γ)]
  · linarith [mul_le_mul_of_nonneg_right hpow (by positivity : 0 ≤ D * h^σ)]

theorem ratio_lt_one (hg : γ < 1) : (2 : ℝ)^γ / 2 < 1 := by
  have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2) hg
  rw [Real.rpow_one] at h
  linarith

theorem tailFactor_pos (hg : γ < 1) : 0 < tailFactor γ := by
  have h : 0 < 1 - (2 : ℝ)^γ / 2 := sub_pos.mpr (ratio_lt_one hg)
  unfold tailFactor
  positivity

theorem sum_shells {M : ℝ → ℝ} {S : ℝ}
    (hd : 0 ≤ D) (hn : 0 < N) (hsg : σ ≤ γ) (hg : γ < 1)
    (hh : 1 ≤ h) (hs : 0 ≤ S) (nonneg : ∀ x, 1 ≤ x → 0 ≤ M x)
    (bound : ∀ x, 1 ≤ x → M x ≤ S * profile D N σ γ x) :
    shells M h ≤ tailFactor γ * S * profile D N σ γ h := by
  let r := (2 : ℝ)^γ / 2
  let A := (2 : ℝ)^γ * S * profile D N σ γ h
  have geo := (hasSum_geometric_of_lt_one (show 0 ≤ r by unfold r; positivity)
    (ratio_lt_one hg)).mul_left A
  have hpow (i : ℕ) : 1 ≤ 2 * (2 : ℝ)^i :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))
  have harg (i : ℕ) : 1 ≤ 2 * (2 : ℝ)^i * h :=
    one_le_mul_of_one_le_of_one_le (hpow i) hh
  have h0 (i : ℕ) : 0 ≤ M (2 * (2 : ℝ)^i * h) / 2^i :=
    div_nonneg (nonneg _ (harg i)) (by positivity)
  have h1 (i : ℕ) : M (2 * (2 : ℝ)^i * h) / 2^i ≤ A * r^i := by
    refine (div_le_div_of_nonneg_right ((bound _ (harg i)).trans
      (mul_le_mul_of_nonneg_left
        (profile_scales hd hn hsg (show 0 < h by linarith) (hpow i)).2 hs))
      (by positivity)).trans ?_
    unfold A r
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity),
      ← Real.rpow_natCast_mul (by norm_num), mul_comm (i : ℝ) γ,
      Real.rpow_mul_natCast (by norm_num), div_pow]
    exact le_of_eq (by ring)
  have summ := Summable.of_nonneg_of_le h0 h1 geo.summable
  refine (summ.tsum_le_tsum h1 geo.summable).trans ?_
  rw [geo.tsum_eq]
  unfold A tailFactor r
  exact le_of_eq (by ring)

end ReturnEntropy
