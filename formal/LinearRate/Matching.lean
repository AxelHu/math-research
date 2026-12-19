import LinearRate.Costs
import LinearRate.Potential

/-! Matching each left endpoint to its reflected right endpoint.
The argument allows missing ranks and makes no hypothesis on the atoms. -/

noncomputable section

namespace LinearRate

open AnalyticSpectrum.Uncross MeasureTheory Finset

variable {X : Type*} [Lattice X] (D : Dimension X)

variable [OrderTop X]

def reverseRank (x : X) : ℕ := D.dim ⊤ - D.dim x

def ends (j : ℕ) : Set (X × X) :=
  {z | reverseRank D (z.1 ⊔ z.2) < j ∧
    j ≤ min (reverseRank D z.1) (reverseRank D z.2)}

def mirror (z : X × X) (i : ℕ) : ℕ := D.dim ⊤ - (D.dim z.1 + D.dim z.2 - i)

theorem dim_lt_top_succ (x : X) : D.dim x < D.dim ⊤ + 1 :=
  Nat.lt_succ_of_le (D.strict.monotone le_top)

theorem reverseRank_lt (x : X) : reverseRank D x < D.dim ⊤ + 1 :=
  Nat.lt_succ_of_le (Nat.sub_le _ _)

omit [OrderTop X] in
theorem reaches_inputs (i : ℕ) (z : X × X) (h : z ∈ reaches D i) :
    i ≤ D.dim z.1 ∧ i ≤ D.dim z.2 := le_min_iff.mp h.2

theorem ends_inputs (i : ℕ) (z : X × X) (h : z ∈ ends D i) :
    i ≤ reverseRank D z.1 ∧ i ≤ reverseRank D z.2 := le_min_iff.mp h.2

omit [OrderTop X] in
theorem reaches_subset (i : ℕ) : reaches D i ⊆ crossings X := by
  intro z h
  have hh := h.1
  obtain ⟨h1, h2⟩ := reaches_inputs D i z h
  rintro (hxy | hyx)
  · rw [inf_eq_left.mpr hxy] at hh
    exact hh.not_ge h1
  rw [inf_eq_right.mpr hyx] at hh
  exact hh.not_ge h2

theorem ends_subset (i : ℕ) : ends D i ⊆ crossings X := by
  intro z h
  have hh := h.1
  obtain ⟨h1, h2⟩ := ends_inputs D i z h
  rintro (hxy | hyx)
  · rw [sup_eq_right.mpr hxy] at hh
    exact hh.not_ge h2
  rw [sup_eq_left.mpr hyx] at hh
  exact hh.not_ge h1

theorem mirror_mem (z : X × X) {i : ℕ} (hi : z ∈ reaches D i) :
    mirror D z i ∈ indices D ∧ z ∈ ends D (mirror D z i) := by
  have ht := dim_lt_top_succ D (z.1 ⊔ z.2)
  have hm := D.modular z.1 z.2
  simp only [indices, mem_Ico, ends, reverseRank, mirror, reaches, lower, Set.mem_setOf_eq] at hi ⊢
  omega

theorem sum_mirror (z : X × X) (f : ℕ → ℝ) :
    ∑ i ∈ indices D, bit (reaches D i) z * f (mirror D z i) =
      ∑ j ∈ indices D, bit (ends D j) z * f j := by
  classical
  simp only [bit, Set.indicator, ite_mul, one_mul, zero_mul, ← sum_filter]
  refine sum_bij (fun i _ => mirror D z i) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    exact mem_filter.mpr (mirror_mem D z (mem_filter.mp hi).2)
  · intro i hi i' hi' he
    have ht := dim_lt_top_succ D (z.1 ⊔ z.2)
    have hm := D.modular z.1 z.2
    simp only [mem_filter, reaches, lower, Set.mem_setOf_eq, mirror] at hi hi' he
    omega
  intro j hj
  have ht := dim_lt_top_succ D (z.1 ⊔ z.2)
  have hm := D.modular z.1 z.2
  refine ⟨D.dim z.1 + D.dim z.2 - (D.dim ⊤ - j), ?_, ?_⟩
  all_goals
    simp only [indices, mem_Ico, ends, reverseRank, mirror, reaches, lower, Set.mem_setOf_eq,
      mem_filter] at hj ⊢
    omega

theorem count_ends (z : X × X) :
    ∑ j ∈ indices D, bit (ends D j) z = deficit D z.1 z.2 := by
  have h := sum_mirror D z (fun _ => 1)
  simp only [mul_one] at h
  exact h.symm.trans (count_reaches D z)

variable [MeasurableSpace X] (op : Operations X) (μ : ProbabilityMeasure X)

theorem reverseRank_measurable (hd : Measurable D.dim) : Measurable (reverseRank D) :=
  (measurable_of_countable (fun n : ℕ => D.dim ⊤ - n)).comp hd

include op in
theorem ends_measurable (hd : Measurable D.dim) (j : ℕ) : MeasurableSet (ends D j) := by
  have hr := reverseRank_measurable D hd
  exact (measurableSet_lt (hr.comp op.join) measurable_const).inter
    (measurableSet_le measurable_const ((hr.comp measurable_fst).min (hr.comp measurable_snd)))

theorem center_complement (hd : Measurable D.dim) {i j k : ℕ} (hik : i ≤ k)
    (hkj : k ≤ j) (hjd : j ≤ D.dim ⊤) :
    center μ D.dim i k + center μ (reverseRank D) (D.dim ⊤ - j) (D.dim ⊤ - k) =
      (μ : Measure X).real (interval D i (j+i)) := by
  let A := beforeSet D.dim i k
  let B := rowSet D.dim i k
  let C := beforeSet (reverseRank D) (D.dim ⊤ - j) (D.dim ⊤ - k)
  have hr : rowSet (reverseRank D) (D.dim ⊤ - j) (D.dim ⊤ - k) = B := by
    ext x
    have hx := dim_lt_top_succ D x
    simp only [B, rowSet, reverseRank, Set.mem_setOf_eq]
    omega
  have he : interval D i (j+i) = (A ∪ B) ∪ C := by
    ext x
    have hx := dim_lt_top_succ D x
    simp only [A, B, C, interval, beforeSet, rowSet, reverseRank, Set.mem_setOf_eq, Set.mem_union]
    omega
  have hd1 : Disjoint A B := Set.disjoint_left.mpr fun _ h h' => h.2.ne h'.2
  have hd2 : Disjoint (A ∪ B) C := by
    apply Set.disjoint_left.mpr
    intro x h h'
    simp only [A, B, C, beforeSet, rowSet, reverseRank, Set.mem_setOf_eq, Set.mem_union] at h h'
    omega
  unfold center before atom
  rw [hr, he, measureReal_union hd2
    (beforeSet_measurable _ (reverseRank_measurable D hd) _ _),
    measureReal_union hd1 (rowSet_measurable _ hd _ _)]
  dsimp only [A, B, C]
  ring

theorem point_costs (hd : Measurable D.dim) (z : X × X) :
    (∑ i ∈ indices D, eventCost μ D.dim i (reaches D i) z) +
      (∑ j ∈ indices D, eventCost μ (reverseRank D) j (ends D j) z) =
      2 * ∑ i ∈ indices D, charge D μ i z := by
  let f := fun j => center μ (reverseRank D) j (reverseRank D z.1) +
    center μ (reverseRank D) j (reverseRank D z.2)
  have he : (∑ j ∈ indices D, eventCost μ (reverseRank D) j (ends D j) z) =
      ∑ i ∈ indices D, bit (reaches D i) z * f (mirror D z i) := (sum_mirror D z f).symm
  rw [he, ← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases h : z ∈ reaches D i
  · let j := D.dim z.1 + D.dim z.2 - i
    have hu := dim_lt_top_succ D (z.1 ⊔ z.2)
    have hm := D.modular z.1 z.2
    have hi := h.1
    obtain ⟨h1, h2⟩ := reaches_inputs D i z h
    have hj : j ≤ D.dim ⊤ := by dsimp only [j]; omega
    have ha := center_complement D μ hd h1 (show D.dim z.1 ≤ j by dsimp only [j]; omega) hj
    have hb := center_complement D μ hd h2 (show D.dim z.2 ≤ j by dsimp only [j]; omega) hj
    rw [show j+i = D.dim z.1 + D.dim z.2 by dsimp only [j]; omega] at ha hb
    rw [eventCost, charge, bit, Set.indicator_of_mem h, one_mul, one_mul, one_mul]
    dsimp only [f, mirror, j, reverseRank] at ha hb ⊢
    linarith only [ha, hb]
  rw [eventCost, charge, bit, Set.indicator_of_notMem h, zero_mul, zero_mul, zero_mul,
    mul_zero, zero_add]

end LinearRate
