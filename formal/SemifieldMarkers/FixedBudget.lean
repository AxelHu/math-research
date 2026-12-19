import SemifieldMarkers.ElementaryClosing

namespace SemifieldMarkers.FixedBudget

open Filter SemifieldMarkers.Progressions SemifieldMarkers.ElementaryEndgame
open scoped Topology

/-- Fixed test/label budgets allow one fixed progression dimension
u and a density bracket uniformly bounded below for large fields. -/
theorem fixed_density_bracket (p d t s L : ℕ) (hp : 1 < p) (hd : 1 ≤ d)
    (ρ c : ℝ) (hρ : 0 < ρ) (hc : c ≤ 1/2) :
    ∃ u : ℕ, 1 ≤ u ∧ ∀ᶠ Q : ℝ in atTop,
      ∀ n r t' s' : ℕ, 0 < r → (n:ℝ) ≤ Q^c → t' ≤ t → s' ≤ s →
      ∀ α β ζ L' : ℝ, ρ ≤ α*β → 0 ≤ ζ → ζ ≤ (p:ℝ)^t → 0 ≤ L' → L' ≤ L →
        let η := min (1/2:ℝ) (1/(2:ℝ)^(d-1))
        let ε := (d:ℝ)*n*Q^(r-1)/(Q^r-1)+2*Q^(-η)
        let τ := (progressionCap p u (d*(2*t'+s')) : ℝ)/(p:ℝ)^u
        ρ/3 ≤ α*β-Real.sqrt (α*β*ζ*ε)-L'*τ := by
  obtain ⟨δ,κ,hδ,hκ,hCap⟩ := progression_cap_p_power p hp
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp
  have hToInf := tendsto_pow_atTop_atTop_of_one_lt hp1
  have hDecay : Tendsto (fun u : ℕ => ((p:ℝ)^u)^(-κ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hκ).comp hToInf
  have hDecay' : Tendsto (fun u : ℕ => (3*(L:ℝ))*((p:ℝ)^u)^(-κ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hDecay.const_mul (3*(L:ℝ))
  have hδu : ∀ᶠ u : ℕ in atTop, ((d*(2*t+s):ℕ):ℝ) ≤ δ*(u:ℝ) := by
    have h := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (((d*(2*t+s):ℕ):ℝ)/δ))
    filter_upwards [h] with u hu
    rw [mul_comm δ ((u:ℕ):ℝ)]
    exact (div_le_iff₀ hδ).mp hu
  have hChoice : ∀ᶠ u : ℕ in atTop,
      1 ≤ u ∧ ((d*(2*t+s):ℕ):ℝ) ≤ δ*(u:ℝ) ∧
        (3*(L:ℝ))*((p:ℝ)^u)^(-κ) < ρ/3 := by
    filter_upwards [eventually_ge_atTop (1:ℕ),hδu,
      (tendsto_order.mp hDecay').2 (ρ/3) (by positivity)] with u hu h₁ h₂
    exact ⟨hu,h₁,h₂⟩
  obtain ⟨u,hu,hbudget,hτsmall⟩ := hChoice.exists
  let η := min (1/2:ℝ) (1/(2:ℝ)^(d-1))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η ≤ 1/2 := min_le_left _ _
  have hQdec : Tendsto (fun Q : ℝ => ((p:ℝ)^t*(3*(d:ℝ)+2))*Q^(-η)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop hη).const_mul ((p:ℝ)^t*(3*(d:ℝ)+2))
  refine ⟨u,hu,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ),
    (tendsto_order.mp hQdec).2 (ρ/9) (by positivity)] with Q hQ hQsmall
  intro n r t' s' hr hn ht' hs' α β ζ L' hAB hζ hζp hL' hL'L
  let τ := (progressionCap p u (d*(2*t'+s')) : ℝ)/(p:ℝ)^u
  have hτ0 : 0 ≤ τ := by dsimp [τ]; positivity
  have hτ : τ ≤ 3*((p:ℝ)^u)^(-κ) := by
    apply hCap u
    refine (?_ : ((d*(2*t'+s'):ℕ):ℝ) ≤ ((d*(2*t+s):ℕ):ℝ)).trans hbudget
    exact_mod_cast Nat.mul_le_mul_left d (by omega : 2*t'+s' ≤ 2*t+s)
  let ε := (d:ℝ)*n*Q^(r-1)/(Q^r-1)+2*Q^(-η)
  have hQ11 : 1 ≤ Q := by linarith
  have hQpow : 2 ≤ Q^r := hQ.trans (by
    simpa only [pow_one] using (pow_le_pow_right₀ hQ11 (show 1 ≤ r from hr)))
  have he0 : 0 ≤ ε := by
    dsimp [ε]
    have : 0 < Q^r-1 := by linarith
    positivity
  have he := eps_power hQ hr hd hc hη1 hn
  have hSmall : ζ*ε ≤ α*β/9 := by
    calc
      _ ≤ (p:ℝ)^t*((3*(d:ℝ)+2)*Q^(-η)) :=
        mul_le_mul hζp he he0 (by positivity)
      _ ≤ ρ/9 := by rw [← mul_assoc]; exact hQsmall.le
      _ ≤ _ := by linarith only [hAB]
  have hProg : L'*τ ≤ α*β/3 := by
    calc
      _ ≤ (L:ℝ)*(3*((p:ℝ)^u)^(-κ)) :=
        mul_le_mul hL'L hτ hτ0 (Nat.cast_nonneg _)
      _ ≤ ρ/3 := by convert hτsmall.le using 1; ring
      _ ≤ _ := by linarith only [hAB]
  have hS : Real.sqrt (α*β*ζ*ε) ≤ α*β/3 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by linarith only [hAB,hρ],?_⟩
    have h := mul_le_mul_of_nonneg_left hSmall (show 0 ≤ α*β by linarith only [hAB,hρ])
    rw [mul_assoc (α*β)]
    nlinarith only [h]
  change ρ/3 ≤ α*β - Real.sqrt (α*β*ζ*ε) - L'*τ
  linarith only [hS,hProg,hAB]

end SemifieldMarkers.FixedBudget
