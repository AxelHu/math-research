import RareLevels.Powers
import Mathlib.Analysis.Convex.Jensen

/-! Pasting models that share their first levels, and the convex chord
bound that keeps the error on lighter columns summable. -/

noncomputable section
namespace RareLevels
open Finset

variable {p β δ x : ℝ}

theorem paste {I : Type*} [Fintype I] (hb : 0 ≤ β) (hb' : β ≤ 1) (hx : 0 ≤ x)
    {v r f : I → ℝ} (hv : ∀ i, 0 < v i) (h₁ : ∑ i, v i = 1)
    (hr : ∀ i, 0 ≤ r i) (hf : ∀ i, f i ≤ (x+r i/v i)^β) :
    ∑ i, v i*f i ≤ (x+∑ i, r i)^β := by
  have hh (i : I) (_ : i ∈ univ) : x+r i/v i ∈ Set.Ici (0:ℝ) :=
    add_nonneg hx (div_nonneg (hr i) (hv i).le)
  have h₂ := (Real.concaveOn_rpow hb hb').le_map_sum (fun i _ => (hv i).le) h₁ hh
  simp only [smul_eq_mul] at h₂
  have he : ∑ i, v i * (x+r i/v i) = x + ∑ i, r i := by
    simp_rw [mul_add]
    rw [sum_add_distrib,← Finset.sum_mul,h₁,one_mul]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    exact mul_div_cancel₀ _ (hv i).ne'
  rw [he] at h₂
  exact le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf i) (hv i).le) h₂

theorem chord {g : ℝ → ℝ} (hg : ConvexOn ℝ (Set.Ici 0) g)
    {r h K : ℝ} (hr : 0 ≤ r) (hrh : r < h)
    (hk : g h - g 0 ≤ K*h) :
    g r - g 0 ≤ K*r := by
  have hh := hr.trans_lt hrh
  have ht := div_nonneg hr hh.le
  have ht' := (div_le_one hh).mpr hrh.le
  have he := hg.2 (show (0:ℝ) ∈ Set.Ici (0:ℝ) from Set.mem_Ici.mpr le_rfl)
    (show h ∈ Set.Ici (0:ℝ) from hh.le) (sub_nonneg.mpr ht') ht (sub_add_cancel _ _)
  simp only [smul_eq_mul,mul_zero,zero_add,div_mul_cancel₀ _ hh.ne'] at he
  have h₁ := mul_le_mul_of_nonneg_right hk ht
  rw [mul_assoc,mul_div_cancel₀ _ hh.ne'] at h₁
  linarith only [h₁,he]

theorem tail_axis (hb : 0 < β) (hb' : β < 1) (hd : 0 ≤ δ)
    {g : ℝ → ℝ} (hg : ConvexOn ℝ (Set.Ici 0) g)
    (h₀ : g 0 = 1-δ) (h : g (δ^β) ≤ (1+δ)^β)
    {r : ℝ} (hr : 0 ≤ r) :
    g r - (1-δ) ≤ max (g r) 1 - 1 + (1+β)*δ^(1-β)*r := by
  have he : δ^(1-β)*δ^β = δ := by
    rw [← Real.rpow_add' hd (by rw [sub_add_cancel]; exact one_ne_zero),
      sub_add_cancel,Real.rpow_one]
  have h₁ : 0 ≤ (1+β)*δ^(1-β) := by positivity
  rcases lt_or_ge r (δ^β) with hrl|hrh
  · have ht := rpow_one_add_le_one_add_mul_self (by linarith : -1 ≤ δ) hb.le hb'.le
    have hu : g (δ^β) - g 0 ≤ (1+β)*δ^(1-β)*δ^β := by
      rw [mul_assoc,he,h₀]
      linarith only [ht,h]
    have hm := chord hg hr hrl hu
    rw [h₀] at hm
    linarith only [hm,le_max_right (g r) (1:ℝ)]
  · have hm := mul_le_mul_of_nonneg_left hrh h₁
    rw [mul_assoc (1+β) _ (δ^β),he] at hm
    linarith only [hm,mul_nonneg hb.le hd,le_max_left (g r) (1:ℝ)]

theorem near_axis {T g : ℝ} (hb : 0 ≤ β) (hb' : β ≤ 1) (hT : 0 ≤ T)
    (hg : g ≤ ((1-δ)+(1+(2:ℝ)^p*T)^β)/2)
    (hc : β*2^p*T ≤ δ/2) :
    g ≤ 1-δ/4 := by
  have h₀ : 0 ≤ (2:ℝ)^p*T := by positivity
  have h₁ := rpow_one_add_le_one_add_mul_self
    (by linarith : -1 ≤ (2:ℝ)^p*T) hb hb'
  linarith only [hg,h₁,hc]

end RareLevels
