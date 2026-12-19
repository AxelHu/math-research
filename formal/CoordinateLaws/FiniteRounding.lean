import CoordinateLaws.EightReduction

/-! End-to-end finite rounding from the bounds on a maximizing table and
the binary candidates. The lower penalty bound for the maximizing table
is needed only after its three offsets are localized. -/

noncomputable section

namespace CoordinateLaws.Optimal.Rounding
open Finset

def binaryChoices : Finset (ℤ × ℤ × ℤ) :=
  (Icc 0 1) ×ˢ ((Icc 0 1) ×ˢ (Icc 0 1))

theorem mem_choices {a b c : ℤ} : (a,b,c) ∈ binaryChoices ↔ Binary a b c := by
  simp only [binaryChoices,mem_product,mem_Icc,Binary,and_assoc]

theorem eight_choices : binaryChoices.card = 8 := by
  norm_num [binaryChoices,Int.card_Icc]
  rfl

theorem penalty_monotone {a b : ℝ} (h : a ≤ b) : penalty a ≤ penalty b := by
  apply Nat.ceil_mono
  linarith only [h]

theorem penalty_transport {D : ℕ → ℕ → ℝ} {L : ℕ} {d u ε : ℝ}
    (h : GapFit D L d ε) (hL : penalty (d-ε) ≤ L) (he : |u-d| + ε ≤ 1/1000) :
    penalty (u-1/1000) ≤ (missingCaps D L).card ∧
      (missingCaps D L).card ≤ penalty (u+1/1000) := by
  obtain ⟨hl,hu⟩ := h.sandwich hL
  have h₁ := le_abs_self (u-d)
  have h₂ := neg_le_abs (u-d)
  exact ⟨(penalty_monotone (by linarith only [he,h₁] : u-1/1000 ≤ d-ε)).trans hl,
    hu.trans (penalty_monotone (by linarith only [he,h₂]))⟩

theorem finite_rounding {p d w : Fin 3 → ℝ} {n : Fin 3 → ℤ} {j : Fin 3 → ℕ}
    {N : ℤ → ℤ → ℤ → ℤ} {x : ℝ} {R : Fin 3 → Fin 3 → ℝ}
    (hp : ∀ i, p i ∈ Set.Ico (0 : ℝ) 1)
    (hm : BinaryModel x (p 0) (p 1) (p 2) N)
    (he : CountEq x (p 0) (p 1) (p 2) (n 0) (n 1) (n 2)
      (j 0) (j 1) (j 2) (N (n 0) (n 1) (n 2)))
    (hmax : ∀ a b c, Binary a b c → N a b c ≤ N (n 0) (n 1) (n 2))
    (hpen : (∀ i, n i ∈ Icc (-4) 5) →
      LowerPenalties (p 0) (p 1) (p 2) (n 0) (n 1) (n 2) (j 0) (j 1) (j 2))
    (hw : ∀ i, 28/100 ≤ w i ∧ w i ≤ 504/1000) (hsum : ∑ i, w i ≤ 11491/10000)
    (hd : ∀ i, d i ≤ 1 + 2/3 * (j i : ℝ) + 1/10000)
    (hcost : (N (n 0) (n 1) (n 2) : ℝ)-x ≤
      4 + (∑ i, (w i * d i - (j i : ℝ))) + 1/10000)
    (hR : ∀ i, ∑ k, |R i k| ≤ 47/100)
    (herr : ∀ i, |((n i : ℝ) - p i) - ∑ k, R i k * d k| ≤ 1/10) :
    (∀ i, n i ∈ Icc (-4) 5) ∧ (∑ i, j i) ≤ 4 ∧
    (∃ a b c, Binary a b c ∧ N a b c = N (n 0) (n 1) (n 2)) ∧
    N (n 0) (n 1) (n 2) ∈ Icc ⌊x + 315/100⌋ (⌊x + 315/100⌋ + 2) := by
  obtain ⟨a,b,c,hbin,hl⟩ := hm.lower (hp 0) (hp 1) (hp 2)
  have hle : (N a b c : ℝ) ≤ (N (n 0) (n 1) (n 2) : ℝ) := by
    exact_mod_cast hmax a b c hbin
  have hnear : 2151/1000 ≤ (N (n 0) (n 1) (n 2) : ℝ)-x := by
    linarith only [hl,hle]
  obtain ⟨hj,hd'⟩ := rounded_budget hw hsum hd hcost hnear
  have hbox : ∀ i, n i ∈ Icc (-4) 5 :=
    fun i => inverse_offset_bound (hp i) hd' (hR i) (herr i)
  exact ⟨hbox,hj,eight_and_three (hp 0) (hp 1) (hp 2) hm he (hpen hbox) hmax
    (rounded_upper hw hsum hd hcost)⟩

end CoordinateLaws.Optimal.Rounding
