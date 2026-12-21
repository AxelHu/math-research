import CutOverlaps.Readable

/-! A lag before recovery can depend on the sample. Its length
is not multiplied by a bound uniform across all samples. -/

noncomputable section
open Set MeasureTheory Filter MobiusOverlaps.Cuts
namespace CutOverlaps.Information

variable {A : Type*} [MeasurableSpace A] (p : Process A)
    {G : ℕ → ℕ → Set (Path A)} {B : Set (Path A)} {ε : ℝ}

theorem failures (mB : MeasurableSet B) (small : p.law.real Bᶜ ≤ ε) (he : 0 < ε)
    (late : ∀ᵐ x ∂p.law, ∀ᶠ i in atTop, ∀ n : ℕ, i < n → shift i x ∈ B → x ∈ G n i) :
    ∀ᵐ x ∂p.law, ∀ᶠ n : ℕ in atTop, (∑ i ∈ Finset.range n, bit (G n i)ᶜ x) ≤ n*(3*ε) := by
  have above : (∫ x, bit Bᶜ x ∂p.law) < 2*ε := by
    rw [bit_mean p.law mB.compl]
    linarith only [small,he]
  have bound := Drift.point_upper (p.ergodic (b := 1) one_ne_zero)
    (bit_measurable mB.compl) (bit_integrable _ mB.compl) (bit_nonneg _) above
  filter_upwards [late,bound] with x hx hb
  obtain ⟨k,all⟩ := eventually_atTop.1 hx
  have large := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop ((k:ℝ)/ε))
  filter_upwards [large,hb] with n hn hg
  rw [Drift.path_total] at hg
  have count : (∑ i ∈ Finset.range n, if i < k then (1:ℝ) else 0) ≤ k := by
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    exact Nat.cast_le.mpr ((Finset.card_le_card (t := Finset.range k) (fun i hi =>
      Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)).trans_eq (Finset.card_range k))
  have hit : (∑ i ∈ Finset.range n, bit (G n i)ᶜ x) ≤
      (∑ i ∈ Finset.range n, if i < k then (1:ℝ) else 0) +
        (∑ i ∈ Finset.range n, bit Bᶜ (shift i x)) := by
    rw [←Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    by_cases first : i < k
    · rw [if_pos first]
      exact (bit_le_one _ _).trans (le_add_of_nonneg_right (bit_nonneg _ _))
    rw [if_neg first,zero_add]
    by_cases good : shift i x ∈ B
    · simp [bit,good,all i (le_of_not_gt first) n (Finset.mem_range.mp hi) good]
    rw [show bit Bᶜ (shift i x) = 1 by simp [bit,good]]
    exact bit_le_one _ _
  linarith only [hit,count,hg,(div_le_iff₀ he).mp hn]

end CutOverlaps.Information
