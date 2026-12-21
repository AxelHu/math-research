import CutOverlaps.PointGrid

/-! The probability of a thickened cell may be larger than
that of the cell, but bounded overlap controls the logarithmic
increase simultaneously over all large levels almost surely. -/

noncomputable section
open Set MeasureTheory Filter MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Cells

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem mass_of_overlap {I : Type*} {E : I → Set Ω} {N : ℕ}
    (t : Finset I) (meas : ∀ i ∈ t, MeasurableSet (E i))
    (few : ∀ x, ∃ s : Finset I, s.card ≤ N ∧ ∀ i ∈ t, x ∈ E i → i ∈ s) :
    ∑ i ∈ t, μ.real (E i) ≤ N := by
  have point (x : Ω) : (∑ i ∈ t, bit (E i) x) ≤ N := by
    obtain ⟨s,card,all⟩ := few x
    have sub : t.filter (fun i => x ∈ E i) ⊆ s :=
      fun i hi => all i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
    have eq (i : I) : bit (E i) x = if x ∈ E i then 1 else 0 := by
      by_cases h : x ∈ E i <;> simp [bit,h]
    simp_rw [eq]
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    exact Nat.cast_le.mpr ((Finset.card_le_card sub).trans card)
  have it (i : I) (hi : i ∈ t) := bit_integrable μ (meas i hi)
  have le := integral_mono (integrable_finset_sum t it) (integrable_const (N:ℝ)) point
  rw [integral_finset_sum t it,integral_const,probReal_univ,one_smul] at le
  exact (Finset.sum_congr rfl (fun i hi => (bit_mean μ (meas i hi)).symm)).trans_le le

theorem enlarged_moment {A : Type*} [MeasurableSpace A] (p : Process A)
    (P : Cells (Path A)) (E : Set (Path A) → Set (Path A)) {C : ℝ}
    (sub : ∀ U, U ⊆ E U) (bound : (∑ U ∈ P.parts, p.law.real (E U)) ≤ C) :
    Moment p.law (fun x => bits (p.law.real (P.atPoint x)) -
      bits (p.law.real (E (P.atPoint x)))) C := by
  let f := fun x => bits (p.law.real (E (P.atPoint x)))
  have quote : Quote p.law P (trivialCells A) C f := by
    constructor
    · intro x y h
      unfold f
      rw [P.stable h.2]
    intro _
    refine ⟨fun U => p.law.real (E U),fun _ => measureReal_nonneg,bound,?_⟩
    intro y _ pos
    rw [pair_trivial] at pos
    exact (code_bits (pos.trans_le (measureReal_mono (sub _)))).le
  refine ⟨_,quote.known.integrable p.law,?_,?_⟩
  · simpa only [one_mul,integral_const,probReal_univ,one_smul] using
      quote.weighted (Known.const _ 1) (fun _ => zero_le_one)
  exact ae_of_all _ fun x => by simp only [payoff,one_score,f,le_refl]

end CutOverlaps.Cells
