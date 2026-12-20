import AnalyticOverlaps.LimitReports

/-! Choose one fixed length ratio and then one fixed exponent. The
choices are independent of the target length and the refinement level. -/

noncomputable section
namespace AnalyticOverlaps.Limit
open AnalyticOverlaps.Slot

/-- The loss parameter δ and comparison length ℓ come from the
one-step graph inequality. The threshold L later contains both the
alphabet size and the smallest letter probability. -/
theorem choose_parameters {ℓ : ℕ} {δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ)
    (L logB : ℝ) (K₀ : ℕ) :
    ∃ (γ : ℝ) (K a : ℕ), 0 < γ ∧ 4*γ*ℓ*Real.log 2 ≤ δ ∧
      0 < K ∧ K₀ ≤ K ∧ ℓ ∣ K ∧ L < γ*K ∧
      K+1 ≤ a ∧ 4*((K : ℝ)+1)*max 1 logB ≤ a := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let γ := δ / (4*ℓ*Real.log 2)
  have hg : 0 < γ := by unfold γ; positivity
  have hrate : 4*γ*ℓ*Real.log 2 ≤ δ := by
    apply le_of_eq
    unfold γ
    field_simp
  obtain ⟨m, hm⟩ := exists_nat_gt (max (K₀ : ℝ) (L/(γ*ℓ)))
  have hm₀ : K₀ < m := by exact_mod_cast (le_max_left _ _).trans_lt hm
  have hm₁ : L < m*(γ*ℓ) :=
    (div_lt_iff₀ (by positivity : 0 < γ*ℓ)).mp ((le_max_right _ _).trans_lt hm)
  let K := ℓ*m
  have hK : m ≤ K := Nat.le_mul_of_pos_left _ hℓ
  have hgain : L < γ*K := by
    dsimp [K]
    rw [Nat.cast_mul]
    exact hm₁.trans_eq (by ring)
  obtain ⟨a, ha⟩ := exists_nat_gt (4*((K : ℝ)+1)*max 1 logB)
  have hA : (K : ℝ)+1 ≤ a := by
    have hsize := mul_le_mul_of_nonneg_left (le_max_left (1:ℝ) logB)
      (by positivity : 0 ≤ 4*((K : ℝ)+1))
    linarith [Nat.cast_nonneg (α := ℝ) K]
  exact ⟨γ,K,a,hg,hrate,by omega,by omega,⟨m,rfl⟩,hgain,by exact_mod_cast hA,ha.le⟩

end AnalyticOverlaps.Limit
