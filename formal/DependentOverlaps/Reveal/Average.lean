import DependentOverlaps.Reveal.Layers

/-!
Average a local entropy inequality over the entire layer of each size.
-/

noncomputable section
namespace DependentOverlaps.Reveal
open Finset

variable {ι : Type*} [DecidableEq ι]

/-- Local inequalities before taking a uniformly random set of unknown slots. -/
structure SectionBounds (s : Finset ι) (a B : ℝ) (f k : Finset ι → ℝ) : Prop where
  positive : 0 < a
  alphabet : 0 ≤ B
  entropy : ∀ t ⊆ s, 0 ≤ f t ∧ f t ≤ (t.card : ℝ) * B
  kl : ∀ t ⊆ s, 0 ≤ k t
  decrease : ∀ t ⊆ s, ∀ i ∈ t, k t ≤ k (t.erase i)
  step : ∀ t ⊆ s, a * t.card ≤
    (∑ i ∈ t, (f t - f (t.erase i) + (k (t.erase i) - k t))) - f t

variable {s : Finset ι} {a B : ℝ} {f k : Finset ι → ℝ}

theorem SectionBounds.average (h : SectionBounds s a B f k) :
    AveragedBounds s.card a B (layer s f) (layer s k) := by
  refine ⟨h.positive, ?_, h.alphabet, ?_, ?_, ?_⟩
  · intro j hj
    have hc : (0 : ℝ) < s.card.choose j := Nat.cast_pos.mpr (Nat.choose_pos hj)
    unfold layer
    refine ⟨div_nonneg (sum_nonneg fun t ht =>
      (h.entropy t (mem_powersetCard.mp ht).1).1) hc.le, (div_le_iff₀ hc).mpr ?_⟩
    calc
      _ ≤ ∑ _t ∈ s.powersetCard j, (j : ℝ) * B := by
        refine sum_le_sum fun t ht => ?_
        obtain ⟨hs,he⟩ := mem_powersetCard.mp ht
        simpa only [he] using (h.entropy t hs).2
      _ = _ := by rw [sum_const, nsmul_eq_mul, card_powersetCard, mul_comm]
  · intro j _
    exact div_nonneg (sum_nonneg fun t ht => h.kl t (mem_powersetCard.mp ht).1)
      (Nat.cast_nonneg _)
  · intro j hj
    have hc : (0 : ℝ) < s.card.choose (j+1) := Nat.cast_pos.mpr (Nat.choose_pos hj)
    apply le_of_mul_le_mul_left _
      (mul_pos hc (show (0 : ℝ) < (j : ℝ)+1 by positivity))
    rw [← same_total k hj, ← erase_total k (Nat.le_of_lt hj)]
    exact sum_le_sum fun t ht => sum_le_sum fun i hi =>
      h.decrease t (mem_powersetCard.mp ht).1 i hi
  intro j hj
  have hc : (0 : ℝ) < s.card.choose (j+1) := Nat.cast_pos.mpr (Nat.choose_pos hj)
  have hs :
      (∑ _t ∈ s.powersetCard (j+1), a * ((j : ℝ)+1)) ≤
        ∑ t ∈ s.powersetCard (j+1),
          ((∑ i ∈ t, (f t - f (t.erase i) + (k (t.erase i) - k t))) - f t) := by
    refine sum_le_sum fun t ht => ?_
    obtain ⟨ht',he⟩ := mem_powersetCard.mp ht
    simpa only [he, Nat.cast_succ] using h.step t ht'
  simp only [sum_sub_distrib, sum_add_distrib] at hs
  rw [sum_const, nsmul_eq_mul, card_powersetCard, same_total f hj, same_total k hj,
    erase_total f (Nat.le_of_lt hj), erase_total k (Nat.le_of_lt hj), layer_total f hj] at hs
  apply le_of_mul_le_mul_left _ hc
  linarith only [hs]

theorem SectionBounds.exponential (h : SectionBounds s a B f k)
    {L : ℕ} (hL : 2*B + a ≤ (L : ℝ)*a) {p : ℝ} (hp : 0 < p) (hcost : k ∅ = -Real.log p) :
    p ≤ Real.exp (-(a * s.card / (2 : ℝ)^(L+1))) := by
  exact h.average.exponential hL hp ((layer_zero s k).trans hcost)

end DependentOverlaps.Reveal
