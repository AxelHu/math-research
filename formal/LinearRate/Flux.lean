import LinearRate.Mass

/-! Exact transport of the rank distribution at each cut. The rank mass
lost from the charged intervals is one half the energy of the signed flux. -/

noncomputable section

namespace LinearRate

open AnalyticSpectrum.Uncross MeasureTheory Finset

variable {X : Type*} [Lattice X] (D : Dimension X)

variable [OrderTop X]

def reflect (i : ℕ) : ℕ := D.dim ⊤ + 1 - i

def below (i : ℕ) : Set X := {x | D.dim x < i}

omit [OrderTop X] in
theorem sorted_below (i : ℕ) (z : X × X) :
    bit (below D i) z.1 + bit (below D i) z.2 =
      (if min (D.dim z.1) (D.dim z.2) < i then (1:ℝ) else 0) +
      (if max (D.dim z.1) (D.dim z.2) < i then (1:ℝ) else 0) := by
  simp only [bit, Set.indicator, below, Set.mem_setOf_eq]
  rcases le_total (D.dim z.1) (D.dim z.2) with h | h
  · rw [min_eq_left h, max_eq_right h]
  rw [min_eq_right h, max_eq_left h, add_comm]

theorem cut_change (i : ℕ) (z : X × X) :
    change (bit (below D i)) z =
      bit (reaches D i) z - bit (ends D (reflect D i)) z := by
  have hu := dim_lt_top_succ D (z.1 ⊔ z.2)
  have ha := D.strict.monotone (show z.1 ⊓ z.2 ≤ z.1 from inf_le_left)
  have hb := D.strict.monotone (show z.1 ⊓ z.2 ≤ z.2 from inf_le_right)
  have hc := D.strict.monotone (show z.1 ≤ z.1 ⊔ z.2 from le_sup_left)
  have hd := D.strict.monotone (show z.2 ≤ z.1 ⊔ z.2 from le_sup_right)
  have h1 : bit (below D i) (z.1 ⊓ z.2) -
      (if min (D.dim z.1) (D.dim z.2) < i then (1:ℝ) else 0) = bit (reaches D i) z := by
    simp only [bit, Set.indicator, below, reaches, lower, Set.mem_setOf_eq]
    split_ifs <;> try norm_num1
    all_goals omega
  have h2 : (if max (D.dim z.1) (D.dim z.2) < i then (1:ℝ) else 0) -
      bit (below D i) (z.1 ⊔ z.2) = bit (ends D (reflect D i)) z := by
    simp only [bit, Set.indicator, below, ends, reflect, reverseRank, Set.mem_setOf_eq]
    split_ifs <;> try norm_num1
    all_goals omega
  rw [change, sorted_below D i z]
  linarith only [h1, h2]

variable [MeasurableSpace X] (op : Operations X) (μ : ProbabilityMeasure X)

def flux (i : ℕ) : ℝ :=
  (pairLaw μ).real (reaches D i) - (pairLaw μ).real (ends D (reflect D i))

def energy : ℝ := ∑ i ∈ range (D.dim ⊤ + 2), flux D μ i ^ 2

omit [OrderTop X] in
theorem below_measurable (hd : Measurable D.dim) (i : ℕ) : MeasurableSet (below D i) :=
  measurableSet_lt hd measurable_const

theorem flux_eq (hd : Measurable D.dim) (i : ℕ) :
    flux D μ i = 2 * (((op.uncross μ : ProbabilityMeasure X) : Measure X).real (below D i)
      - (μ : Measure X).real (below D i)) := by
  have ht : Test (bit (below D i)) :=
    fun _ _ => (integrable_const _).indicator (below_measurable D hd i)
  have hl : Integrable (bit (reaches D i)) (pairLaw μ) :=
    (integrable_const _).indicator (reaches_measurable D op hd i)
  have hr : Integrable (bit (ends D (reflect D i))) (pairLaw μ) :=
    (integrable_const _).indicator (ends_measurable D op hd _)
  obtain ⟨_, he⟩ := op.change_formula μ ht
  change (∫ z, change (bit (below D i)) z ∂pairLaw μ) = _ at he
  simp_rw [cut_change D] at he
  rw [integral_sub hl hr, bit_mass (reaches_measurable D op hd i),
    bit_mass (ends_measurable D op hd _), bit_mass (below_measurable D hd i),
    bit_mass (below_measurable D hd i)] at he
  exact he

omit [OrderTop X] in
theorem interval_sub (hd : Measurable D.dim) {i j : ℕ} (hij : i ≤ j) :
    (μ : Measure X).real (interval D i (j+i)) =
      (μ : Measure X).real (below D (j+1)) - (μ : Measure X).real (below D i) := by
  have he : below D (j+1) = below D i ∪ interval D i (j+i) := by
    ext x
    simp only [below, interval, Set.mem_union, Set.mem_setOf_eq]
    omega
  have hs : Disjoint (below D i) (interval D i (j+i)) :=
    Set.disjoint_left.mpr fun _ h h' => h.not_ge h'.1
  rw [he, measureReal_union hs (interval_measurable D hd _ _), add_sub_cancel_left]

theorem charge_flux (hd : Measurable D.dim) (z : X × X) (i : ℕ) :
    2 * (charge D μ i z - charge D (op.uncross μ) i z) =
      bit (reaches D i) z * (flux D μ i - flux D μ (reflect D (mirror D z i))) := by
  by_cases h : z ∈ reaches D i
  · let j := D.dim z.1 + D.dim z.2 - i
    have ht := dim_lt_top_succ D (z.1 ⊔ z.2)
    have hm := D.modular z.1 z.2
    have hi := h.1
    obtain ⟨h1, h2⟩ := reaches_inputs D i z h
    have hij : i ≤ j := by dsimp only [j]; omega
    have he : reflect D (mirror D z i) = j+1 := by
      dsimp only [j, reflect, mirror]
      omega
    rw [charge, charge, bit, Set.indicator_of_mem h, one_mul, one_mul, one_mul, he,
      show D.dim z.1 + D.dim z.2 = j+i by dsimp only [j]; omega,
      interval_sub D μ hd hij, interval_sub D (op.uncross μ) hd hij,
      flux_eq D op μ hd i, flux_eq D op μ hd (j+1)]
    ring
  rw [charge, charge, bit, Set.indicator_of_notMem h, zero_mul, zero_mul, zero_mul,
    sub_zero, mul_zero]

theorem sum_charge_flux (hd : Measurable D.dim) (z : X × X) :
    2 * ((∑ i ∈ indices D, charge D μ i z) - (∑ i ∈ indices D, charge D (op.uncross μ) i z)) =
      (∑ i ∈ indices D, bit (reaches D i) z * flux D μ i) -
        (∑ j ∈ indices D, bit (ends D j) z * flux D μ (reflect D j)) := by
  rw [← sum_sub_distrib, mul_sum, ← sum_mirror D z (fun j => flux D μ (reflect D j)),
    ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [charge_flux D op μ hd z i, mul_sub]

end LinearRate
