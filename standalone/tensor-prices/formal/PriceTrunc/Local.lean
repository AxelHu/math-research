module

public import PriceTrunc.Flat

/-!
# The local truncation inequality

The projection depends only on the rectangular operator and the
threshold. Its loss estimate therefore applies simultaneously to every
flat target, including targets with different environment dimensions.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Truncation

open Module Real

variable {ι κ σ : Type*} [Fintype ι] [Fintype κ] [Fintype σ]
    {B : Register ι →L[ℂ] Register κ} {R s : ℝ}

theorem normalized_contraction (hR : 0 < R) (hb : ‖B‖ ≤ R) :
    ‖(R : ℂ)⁻¹ • B‖ ≤ 1 := by
  rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR,
    inv_mul_le_iff₀ hR,mul_one]
  exact hb

theorem Flat.discarded_le {V : Register (κ × σ)} (hV : Flat V)
    (K : Submodule ℂ (Register κ)) (hR : 0 < R)
    (hrank : (finrank ℂ Kᗮ : ℝ) ≤ hsSq B / R^2)
    (henergy : hsSq B ≤ Fintype.card κ * exp s) :
    ‖localApply (1 - K.starProjection) V‖ ≤ exp (s / 2) / R := by
  apply (sq_le_sq₀ (norm_nonneg _) (div_pos (exp_pos _) hR).le).mp
  rw [hV.discarded_sq,div_pow,sq,← exp_add,add_halves]
  by_cases hd : Fintype.card κ = 0
  · rw [hd,Nat.cast_zero,div_zero]
    exact div_nonneg (exp_pos _).le (sq_nonneg R)
  have hp : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  rw [div_le_iff₀ hp,mul_comm _ (Fintype.card κ : ℝ),← mul_div_assoc]
  exact hrank.trans (div_le_div_of_nonneg_right henergy (sq_nonneg R))

/-- A left projection with explicit operator norm, rank and normalized
loss guarantees. The last clause is uniform over all flat targets. -/
theorem truncate_flat (B : Register ι →L[ℂ] Register κ) (hR : 0 < R)
    (henergy : hsSq B ≤ Fintype.card κ * exp s) :
    ∃ K : Submodule ℂ (Register κ),
      ‖K.starProjection.comp B‖ ≤ R ∧
      (finrank ℂ ((1 - K.starProjection).toLinearMap.range) : ℝ) ≤ hsSq B / R^2 ∧
      ‖(R : ℂ)⁻¹ • (K.starProjection.comp B)‖ ≤ 1 ∧
      ∀ {σ : Type*} [Fintype σ] (V : Register (κ × σ)), Flat V →
        ‖localApply (1 - K.starProjection) V‖ ≤ exp (s / 2) / R := by
  obtain ⟨K,hb,hr⟩ := truncate B hR
  refine ⟨K,hb,?_,normalized_contraction hR hb,fun _ hV => ?_⟩
  · rw [complement_range]
    exact hr
  exact hV.discarded_le K hR hr henergy

/-- With the threshold in the circuit estimate, the allowed local
error is exactly the original overlap divided by twice the site count. -/
theorem overlap_budget (m : ℕ) (s t : ℝ) :
    exp (s / 2) / (2 * m * exp ((s + 2 * t) / 2)) = exp (-t) / (2 * m) := by
  rw [div_mul_eq_div_div_swap,← exp_sub]
  rw [show s / 2 - (s + 2 * t) / 2 = -t by ring]

end PhasePrices.Truncation
