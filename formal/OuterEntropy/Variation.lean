import OuterEntropy.Gain

/-! A variation in a single information field. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace OuterEntropy.Pruning

variable {Ω ι : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {D : ι → MeasurableSpace Ω} {t : ι → ℝ} {A : Set Ω}

theorem variation (sub : ∀ i, D i ≤ m) (ht : ∀ i, 0 ≤ t i) (hs : Summable t)
    (B : Cuts D) (hB : ∀ C, B ≤ C → potential μ t A C ≤ potential μ t A B)
    (i : ι) (E : Set Ω) (hE : MeasurableSet[D i] E) :
    t i * μ.real (E \ B.val i) ≤ μ.real (keep A B ∩ E) := by
  classical
  let C : Cuts D := ⟨fun j => if i = j then B.val i ∪ E else B.val j, by
    intro j
    dsimp only
    split
    · subst j
      exact (B.property i).union hE
    · exact B.property j⟩
  have hi : C.val i = B.val i ∪ E := if_pos rfl
  have hj {j} (h : i ≠ j) : C.val j = B.val j := if_neg h
  have hle : B ≤ C := by
    intro j
    by_cases h : i = j
    · subst j
      exact hi.symm ▸ subset_union_left
    · exact (hj h).ge
  have hkeep : keep A C = keep A B \ E := by
    ext x
    constructor
    · intro hx
      refine ⟨keep_antitone A hle hx, fun he => hx.2 (mem_iUnion.mpr ⟨i,?_⟩)⟩
      rw [hi]
      exact Or.inr he
    · intro hx
      refine ⟨hx.1.1, fun h => ?_⟩
      obtain ⟨j,hj'⟩ := mem_iUnion.mp h
      by_cases he : i = j
      · subst j
        rw [hi] at hj'
        exact hj'.elim (fun h => hx.1.2 (mem_iUnion.mpr ⟨i,h⟩)) hx.2
      · rw [hj he] at hj'
        exact hx.1.2 (mem_iUnion.mpr ⟨j,hj'⟩)
  have hsum :
      (∑' j, t j * μ.real (C.val j)) - (∑' j, t j * μ.real (B.val j)) =
        t i * μ.real (E \ B.val i) := by
    rw [← (cost_summable μ ht hs C).tsum_sub (cost_summable μ ht hs B)]
    rw [tsum_eq_single i]
    · rw [hi, ← measureReal_add_diff (sub i _ (B.property i)), mul_add, add_sub_cancel_left]
    · intro j h
      rw [hj (Ne.symm h), sub_self]
  have hpay := hB C hle
  unfold potential at hpay
  rw [hkeep] at hpay
  linarith only [hsum, hpay, measureReal_diff_add_inter (μ := μ) (s := keep A B) (sub i _ hE)]

end OuterEntropy.Pruning
