import LinearRate.Cuts

/-! Complementary costs above mass one half. An endpoint row can be
completed to a full distribution by moving all preceding ranks to a
single final rank. Reversing this completed order handles complements. -/

noncomputable section

namespace LinearRate

open AnalyticSpectrum.Uncross MeasureTheory Finset

variable {X : Type*} [MeasurableSpace X] (μ : ProbabilityMeasure X) (r : X → ℕ)

def restartRank (i N : ℕ) (x : X) : ℕ := if i ≤ r x then r x else N

theorem restart_measurable (hr : Measurable r) (i N : ℕ) :
    Measurable (restartRank r i N) :=
  (measurable_of_countable (fun k : ℕ => if i ≤ k then k else N)).comp hr

theorem center_restart (i : ℕ) {N : ℕ} (hN : ∀ x, r x < N) (x : X) (hx : i ≤ r x) :
    center μ r i (r x) = center μ (restartRank r i N) 0 (restartRank r i N x) := by
  have ha : rowSet (restartRank r i N) 0 (restartRank r i N x) = rowSet r i (r x) := by
    ext y
    have h := hN x
    simp only [rowSet, restartRank, if_pos hx, Set.mem_setOf_eq]
    split_ifs <;> omega
  have hb : beforeSet (restartRank r i N) 0 (restartRank r i N x) = beforeSet r i (r x) := by
    ext y
    have h := hN x
    simp only [beforeSet, restartRank, if_pos hx, Set.mem_setOf_eq]
    split_ifs <;> omega
  unfold center before atom
  rw [ha, hb]

theorem center_reverse (hr : Measurable r) {N : ℕ} (hN : ∀ x, r x ≤ N) (x : X) :
    center μ r 0 (r x) + center μ (fun y => N - r y) 0 (N - r x) = 1 := by
  let A := beforeSet r 0 (r x)
  let B := rowSet r 0 (r x)
  let C := beforeSet (fun y => N - r y) 0 (N - r x)
  have hx := hN x
  have hr' : Measurable (fun y => N - r y) :=
    (measurable_of_countable (fun n : ℕ => N-n)).comp hr
  have he : rowSet (fun y => N - r y) 0 (N - r x) = B := by
    ext y
    have hy := hN y
    simp only [B, rowSet, Set.mem_setOf_eq]
    omega
  have hu : (A ∪ B) ∪ C = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    have hy := hN y
    rcases lt_trichotomy (r y) (r x) with hl | heq | hg
    · exact Or.inl (Or.inl ⟨Nat.zero_le _, hl⟩)
    · exact Or.inl (Or.inr ⟨Nat.zero_le _, heq⟩)
    exact Or.inr ⟨Nat.zero_le _, show N - r y < N - r x by omega⟩
  have hd1 : Disjoint A B := Set.disjoint_left.mpr fun _ h h' => h.2.ne h'.2
  have hd2 : Disjoint (A ∪ B) C := by
    apply Set.disjoint_left.mpr
    intro y h h'
    simp only [A, B, C, beforeSet, rowSet, Set.mem_setOf_eq, Set.mem_union] at h h'
    omega
  have hh : (μ : Measure X).real ((A ∪ B) ∪ C) = 1 := by rw [hu, probReal_univ]
  rw [measureReal_union hd2 (beforeSet_measurable _ hr' _ _),
    measureReal_union hd1 (rowSet_measurable _ hr _ _)] at hh
  unfold center before atom
  rw [he]
  dsimp only [A, B, C] at hh ⊢
  linarith only [hh]

theorem center_mean (hr : Measurable r) {N : ℕ} (hN : ∀ x, r x < N) :
    (∫ x, center μ r 0 (r x) ∂(μ : Measure X)) = 1/2 := by
  have htel (n : ℕ) :
      2 * (∑ k ∈ range n, atom μ r 0 k * center μ r 0 k) =
        before μ r 0 n ^ 2 - before μ r 0 0 ^ 2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, mul_add, ih, before_step μ r hr,
        show center μ r 0 n = before μ r 0 n + atom μ r 0 n / 2 from rfl]
      ring
  have h0 : before μ r 0 0 = 0 := by
    simp [before, beforeSet]
  have h1 : before μ r 0 N = 1 := by
    have hu : beforeSet r 0 N = Set.univ :=
      Set.eq_univ_of_forall fun x => ⟨Nat.zero_le _, hN x⟩
    rw [before, hu, probReal_univ]
  have hh := htel N
  rw [h0, h1] at hh
  have he := integral_rank μ r hr 0 hN (center μ r 0)
  simp only [Nat.zero_le, if_true] at he
  linarith only [hh, he]

theorem full_cost (hr : Measurable r) {N : ℕ} (hN : ∀ x, r x < N) :
    cost μ r 0 Set.univ = 1 := by
  have hm : Measurable (fun x => center μ r 0 (r x)) :=
    (measurable_of_countable (center μ r 0)).comp hr
  have hi := bounded_integrable hm (fun x => center_nonneg μ r 0 (r x))
    (fun x => center_le μ r 0 (r x)) (μ : Measure X)
  have he (x : X) : (∫ y, eventCost μ r 0 Set.univ (x,y) ∂(μ : Measure X)) =
      center μ r 0 (r x) + 1/2 := by
    simp only [eventCost, bit, Set.indicator_univ, one_mul]
    rw [integral_add (integrable_const _) hi, integral_const, probReal_univ,
      one_smul, center_mean μ r hr hN]
  unfold cost pairLaw
  rw [integral_prod _ (eventCost_test μ r 0 _ hr MeasurableSet.univ _)]
  simp_rw [he]
  rw [integral_add hi (integrable_const _), integral_const, probReal_univ, one_smul,
    center_mean μ r hr hN]
  norm_num

theorem complementary_cost (i : ℕ) (E : Set (X × X)) (hr : Measurable r)
    {N : ℕ} (hN : ∀ x, r x < N) (he : MeasurableSet E)
    (hi : ∀ z ∈ E, i ≤ r z.1 ∧ i ≤ r z.2) :
    endpointFloor (1 - (pairLaw μ).real E) ≤ cost μ r i E + 1 - 2 * (pairLaw μ).real E := by
  let p := restartRank r i N
  let q := fun x => N - p x
  have hp : Measurable p := restart_measurable r hr i N
  have hq : Measurable q := (measurable_of_countable (fun n : ℕ => N-n)).comp hp
  have hb (x : X) : p x ≤ N := by
    unfold p restartRank
    split_ifs
    · exact (hN x).le
    exact le_rfl
  have hj (x : X) : q x < N+1 := Nat.lt_succ_of_le (Nat.sub_le _ _)
  have hc (x : X) : center μ p 0 (p x) + center μ q 0 (q x) = 1 :=
    center_reverse μ p hp hb x
  have hu (z : X × X) :
      eventCost μ r i E z + 2 * bit Eᶜ z =
        eventCost μ p 0 Set.univ z + eventCost μ q 0 Eᶜ z := by
    by_cases h : z ∈ E
    · have ho : z ∉ Eᶜ := fun he' => he' h
      simp only [eventCost, bit, Set.indicator_of_mem h, Set.indicator_of_notMem ho,
        Set.indicator_univ, one_mul, zero_mul, mul_zero, add_zero]
      rw [center_restart μ r i hN z.1 (hi z h).1, center_restart μ r i hN z.2 (hi z h).2]
    have ho : z ∈ Eᶜ := h
    simp only [eventCost, bit, Set.indicator_of_mem ho, Set.indicator_of_notMem h,
      Set.indicator_univ, one_mul, zero_mul, mul_one, zero_add]
    linarith only [hc z.1, hc z.2]
  have hi1 := eventCost_test μ r i E hr he (pairLaw μ)
  have hi2 : Integrable (bit Eᶜ) (pairLaw μ) := (integrable_const _).indicator he.compl
  have hi3 := eventCost_test μ p 0 _ hp MeasurableSet.univ (pairLaw μ)
  have hi4 := eventCost_test μ q 0 _ hq he.compl (pairLaw μ)
  have hev := integral_congr_ae (μ := pairLaw μ) (Filter.Eventually.of_forall hu)
  rw [integral_add hi1 (hi2.const_mul 2), integral_const_mul, bit_mass he.compl,
    integral_add hi3 hi4] at hev
  change cost μ r i E + 2 * (pairLaw μ).real Eᶜ =
    cost μ p 0 Set.univ + cost μ q 0 Eᶜ at hev
  rw [full_cost μ p hp (fun x => Nat.lt_succ_of_le (hb x))] at hev
  have hmass : (pairLaw μ).real Eᶜ = 1 - (pairLaw μ).real E := by
    have hh := measureReal_union (μ := pairLaw μ) disjoint_compl_right he.compl
    rw [Set.union_compl_self, probReal_univ] at hh
    linarith only [hh]
  rw [← hmass]
  have hh := optimize_event μ q 0 Eᶜ hq hj he.compl
    (fun z _ => ⟨Nat.zero_le _, Nat.zero_le _⟩)
  linarith only [hev, hh, hmass]

end LinearRate
