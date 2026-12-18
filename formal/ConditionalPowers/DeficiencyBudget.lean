import ConditionalPowers.HistoryDeletion
import ConditionalPowers.HistoryCounting
import Mathlib.Tactic

/-! The three types of true terminal histories in the proof that
deficient nodes are rare. This isolates the geometric inputs:
prescribed-cell primary tubes, witness tubes, and complete marked
children of the past node. -/
noncomputable section
namespace ConditionalPowers.DeficiencyBudget
open Finset HistoryDeletion HistoryCounting
variable {I C : Type*} [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C]

theorem unmarked_pass_threshold {N γ τ defc miss mark extra : ℝ}
    (hN : 0≤N) (hγ : 0≤γ) (hτ : τ≤γ/8) (hDef : γ*N≤defc)
    (hMiss : miss≤defc/2) (hMark : mark≤τ*N) (hExtra : defc-miss-mark≤extra) :
    γ/4*N≤extra := by
  nlinarith only [mul_le_mul_of_nonneg_right hτ hN,mul_nonneg hγ hN,hDef,hMiss,hMark,hExtra]

theorem primary_secondary_budget {N J k ρ δ ζ τ mark extra z : ℝ}
    (hN : 0≤N) (hJ : 0≤J) (hk : 0≤k) (hρ : 0≤ρ) (hδ : 0≤δ)
    (hρ' : ρ≤ζ*δ/8) (hτ : k*τ≤ζ*δ/8)
    (hm : 0≤mark) (he : 0≤extra)
    (hm' : mark≤τ*N) (he' : ζ*N≤extra)
    (hz : J*((N-mark-extra)*(k-ρ)+extra*(k+δ))≤z) :
    N*J*(k+3*ζ*δ/4)≤z := by
  refine le_trans ?_ hz
  have h₁ := mul_le_mul_of_nonneg_right hρ' hN
  have h₂ := mul_le_mul_of_nonneg_left hm' hk
  have h₃ := mul_le_mul_of_nonneg_right hτ hN
  have h₄ := mul_le_mul_of_nonneg_right he' hδ
  have hh : N*(k+3*ζ*δ/4)≤(N-mark-extra)*(k-ρ)+extra*(k+δ) := by
    nlinarith only [h₁,h₂,h₃,h₄,mul_nonneg hm hρ,mul_nonneg he hρ]
  have H := mul_le_mul_of_nonneg_left hh hJ
  nlinarith only [H]

theorem deficient_history_coverage (defc miss mark extra : I→ℝ) {N γ τ : ℝ}
    (hN : 0≤N) (hγ : 0≤γ) (hτ : τ≤γ/8) (hExtra : ∀ i, defc i-miss i-mark i≤extra i) :
    univ.filter (fun i=>γ*N≤defc i) ⊆
      univ.filter (fun i=>τ*N<mark i) ∪
      univ.filter (fun i=>γ*N≤defc i ∧ defc i/2≤miss i) ∪
      univ.filter (fun i=>γ/4*N≤extra i ∧ mark i≤τ*N) := by
  intro i hi
  have hDef := (Finset.mem_filter.mp hi).2
  by_cases hMark : τ*N<mark i
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨mem_univ _,hMark⟩))
  · by_cases hMiss : defc i/2≤miss i
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mem_univ _,hDef,hMiss⟩))
    · have hS := unmarked_pass_threshold hN hγ hτ hDef (le_of_lt (lt_of_not_ge hMiss))
          (le_of_not_gt hMark) (hExtra i)
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mem_univ _,hS,le_of_not_gt hMark⟩)

theorem deficient_history_bound (p : I→ℝ) (cell : I→C) (defc miss mark extra : I→ℝ) {N γ τ : ℝ}
    (hN : 0≤N) (hγ : 0≤γ) (hτ : τ≤γ/8) (hExtra : ∀ i,defc i-miss i-mark i≤extra i)
    (hp : ∀ i,0≤p i) (hp1 : ∑ i,p i≤1)
    {a b c : ℝ} (hb : 0≤b)
    (hM : (∑ i with τ*N<mark i,p i)≤a)
    (hD : ∀ k, (∑ i∈(univ.filter (fun i=>γ*N≤defc i ∧ defc i/2≤miss i)).filter
          (fun i=>cell i=k),p i)≤b*(∑ i with cell i=k,p i))
    (hC : (∑ i with γ/4*N≤extra i ∧ mark i≤τ*N,p i)≤c) :
    (∑ i with γ*N≤defc i,p i)≤a+b+c :=
  total_deletion p cell _ _ _ _ hp hp1 hb hM hD hC
    (deficient_history_coverage defc miss mark extra hN hγ hτ hExtra)

end ConditionalPowers.DeficiencyBudget
