import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The original prefix-information increment is o(T) on [T,3T],
uniformly in the stopped-prefix time, from uniform real-time
entropy increments and a fixed shifted-grid comparison error. -/
noncomputable section
namespace MultiplicativeConvolutions.ExchangeGrowthFromRates

theorem window_information_growth {S : Type*}
    (A : ℝ→ℝ) (I : S→ℝ→ℝ→ℝ) (D C E : ℝ) (hC : 0≤C) (hE : 0≤E)
    (hCompare : ∀ s k t,0≤k→0≤t→|A (k+t)-A t-I s k t|≤C)
    (hUpper : ∀ t b,0≤t→0≤b→A (t+b)-A t≤D*b+E)
    (hLower : ∀ η>0,∃ L : ℝ,0≤L ∧ ∀ t b,0≤t→0≤b→(D-η)*b-L≤A (t+b)-A t)
    (ε : ℝ) (hε : 0<ε) :
    ∃ T₀>0,∀ T≥T₀,∀ s k t₁ t₂,0≤k→T≤t₁→t₁≤t₂→t₂≤3*T→
      I s k t₂-I s k t₁≤ε*T := by
  let η := ε/4
  have hη : 0<η := by unfold η; positivity
  obtain ⟨L,hL,hLo⟩ := hLower η hη
  let T₀ := ((2*C+E+L)+1)/(ε/2)
  have hT₀ : 0<T₀ := div_pos (by linarith only [hC,hE,hL]) (by linarith only [hε])
  refine ⟨T₀,hT₀,?_⟩
  intro T hT s k t₁ t₂ hk h₁ h₂ h₃
  let d := t₂-t₁
  have hd : 0≤d := sub_nonneg.mpr h₂
  have ht₁ : 0≤t₁ := hT₀.le.trans (hT.trans h₁)
  have hA₁ := hCompare s k t₁ hk ht₁
  have hA₂ := hCompare s k t₂ hk (ht₁.trans h₂)
  have hU := hUpper (k+t₁) d (add_nonneg hk ht₁) hd
  have hL' := hLo t₁ d ht₁ hd
  have hX : (k+t₁)+d=k+t₂ := by unfold d; ring
  have hY : t₁+d=t₂ := by unfold d; ring
  rw [hX] at hU
  rw [hY] at hL'
  have hD : d≤2*T := by unfold d; linarith only [h₁,h₃]
  have hR : (2*C+E+L)+1≤(ε/2)*T := by
    have H := (div_le_iff₀ (show 0<ε/2 by linarith only [hε])).mp hT
    nlinarith only [H]
  have hMul := mul_le_mul_of_nonneg_left hD hη.le
  unfold η at hMul hL'
  linarith only [(abs_le.mp hA₁).2,(abs_le.mp hA₂).1,hU,hL',hMul,hR]

end MultiplicativeConvolutions.ExchangeGrowthFromRates
