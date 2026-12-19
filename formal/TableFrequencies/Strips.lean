import TableFrequencies.Frequency

/-! The open lower side in shrinking exceptional strips matters on a resonant
orbit. This argument uses only frequencies of fixed strips and an eventual
inclusion, with no rate of equidistribution. -/

noncomputable section
namespace TableFrequencies

open Finset Classical

theorem hits_eventual {P Q : ℕ → Prop} {N : ℕ}
    (h : ∀ t, N ≤ t → P t → Q t) (m L : ℕ) :
    hits P m L ≤ N + hits Q m L := by
  have hs : (∑ t ∈ range L, indicator (t < N)) ≤ (N : ℝ) := by
    have hsub : ((range L).filter fun t => t < N) ⊆ range N :=
      fun _ ht => mem_range.mpr (mem_filter.mp ht).2
    have hcard := card_le_card hsub
    rw [card_range] at hcard
    have hsum : (∑ t ∈ range L, indicator (t < N)) =
        ∑ t ∈ (range L).filter (fun t => t < N), (1 : ℝ) := by
      rw [sum_filter]
      apply sum_congr rfl
      intro t _
      by_cases ht : t < N <;> simp [indicator,ht]
    rw [hsum]
    simpa using (Nat.cast_le (α := ℝ)).mpr hcard
  calc
    _ ≤ ∑ t ∈ range L, (indicator (t < N)+indicator (Q (m+t))) := by
      apply sum_le_sum
      intro t _
      by_cases ht : t < N
      · rw [show indicator (t < N) = 1 by simp [indicator,ht]]
        exact (indicator_le_one _).trans (le_add_of_nonneg_right (indicator_nonneg _))
      by_cases hp : P (m+t)
      · have hq := h (m+t) (by omega) hp
        simp [indicator,ht,hp,hq]
      · rw [show indicator (P (m+t)) = 0 by simp [indicator,hp]]
        exact add_nonneg (indicator_nonneg _) (indicator_nonneg _)
    _ ≤ _ := by
      rw [sum_add_distrib]
      exact add_le_add hs le_rfl

theorem thin_from_fixed {P : ℕ → Prop} {Q : ℝ → ℕ → Prop}
    (he : ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ t, N ≤ t → P t → Q δ t)
    (hf : ∀ ε : ℝ, 0 < ε → ∃ δ ρ : ℝ, 0 < δ ∧ ρ ≤ ε ∧ UniformFrequency (Q δ) ρ) :
    UniformFrequency P 0 := by
  intro ε hε
  have hε' : 0 < ε/3 := by positivity
  obtain ⟨δ,ρ,hδ,hρ,hq⟩ := hf (ε/3) hε'
  obtain ⟨N,hN⟩ := he δ hδ
  obtain ⟨A,hA⟩ := hq (ε/3) hε'
  obtain ⟨B,hB⟩ := exists_nat_gt ((N : ℝ)/(ε/3))
  refine ⟨max A B,?_⟩
  intro m L hL
  have ha := (abs_le.mp (hA m L ((le_max_left _ _).trans hL))).2
  have hb : (N : ℝ) ≤ L*(ε/3) := by
    apply (div_le_iff₀ hε').mp
    exact hB.le.trans (Nat.cast_le.mpr ((le_max_right _ _).trans hL))
  have hc := mul_le_mul_of_nonneg_right hρ (Nat.cast_nonneg (α := ℝ) L)
  rw [zero_mul,sub_zero,abs_of_nonneg (hits_nonneg _ _ _)]
  linarith only [ha,hb,hc,hits_eventual hN m L]

variable {ι σ : Type*} {d : ℕ}

def strip (f : ι → ℕ → ℝ) (δ : ℝ) (t : ℕ) :=
  ∃ i, 0 < f i t ∧ f i t ≤ δ

/-- This is the transfer from the orbit model to actual word counts.
The measure input refers exclusively to fixed strips and model words. -/
theorem frequency_from_strips {f : ι → ℕ → ℝ} {x y : ℕ → σ}
    {word : Fin d → σ} {ρ C : ℝ} {N : ℕ}
    (he : ∀ t, N ≤ t → disagree x y t → strip f (C/t) t)
    (hf : ∀ ε : ℝ, 0 < ε → ∃ δ μ : ℝ, 0 < δ ∧ μ ≤ ε ∧ UniformFrequency (strip f δ) μ)
    (hy : UniformFrequency (wordAt y word) ρ) :
    UniformFrequency (wordAt x word) ρ := by
  refine word_frequency_transfer (thin_from_fixed ?_ hf) hy
  intro δ hδ
  obtain ⟨M,hM⟩ := exists_nat_gt (C/δ)
  refine ⟨max N (M+1),?_⟩
  intro t ht hdiff
  obtain ⟨i,hi,hi'⟩ := he t ((le_max_left _ _).trans ht) hdiff
  refine ⟨i,hi,hi'.trans ?_⟩
  have hMt : M+1 ≤ t := (le_max_right _ _).trans ht
  have hp : 0 < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_le_iff₀ hp,mul_comm]
  exact (div_le_iff₀ hδ).mp (hM.le.trans (Nat.cast_le.mpr (by omega)))

end TableFrequencies
