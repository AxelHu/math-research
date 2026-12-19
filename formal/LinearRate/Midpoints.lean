import LinearRate.Intervals

/-! Endpoint estimates for a finite distribution of ranks. All integrals
remain on the original probability space, so ties can carry arbitrary mass. -/

noncomputable section

namespace LinearRate

open AnalyticSpectrum.Uncross MeasureTheory Finset

theorem midpoint_linear {a : ℝ} (ha : 0 ≤ a) (t : ℝ) :
    2 * a * max 0 (t - a / 2) ≤ (max 0 t)^2 - (max 0 (t - a))^2 := by
  rcases le_total (t - a / 2) 0 with h | h
  · rw [max_eq_left h, mul_zero]
    exact sub_nonneg.mpr (pow_le_pow_left₀ (le_max_left _ _)
      (max_le_max le_rfl (sub_le_self _ ha)) 2)
  rw [max_eq_right h, max_eq_right (by linarith : 0 ≤ t)]
  rcases le_total (t - a) 0 with h' | h'
  · rw [max_eq_left h']
    linarith only [sq_nonneg (t - a)]
  rw [max_eq_right h']
  exact le_of_eq (by ring)

theorem midpoint_square {a : ℝ} (ha : 0 ≤ a) (t : ℝ) :
    3 * a * (max 0 (t - a / 2))^2 ≤ (max 0 t)^3 - (max 0 (t - a))^3 := by
  rcases le_total (t - a / 2) 0 with h | h
  · rw [max_eq_left h, zero_pow (by decide : 2 ≠ 0), mul_zero]
    exact sub_nonneg.mpr (pow_le_pow_left₀ (le_max_left _ _)
      (max_le_max le_rfl (sub_le_self _ ha)) 3)
  rw [max_eq_right h, max_eq_right (by linarith : 0 ≤ t)]
  rcases le_total (t - a) 0 with h' | h'
  · rw [max_eq_left h']
    have hb := pow_le_pow_left₀ (by linarith : 0 ≤ a - t) (by linarith : a - t ≤ a / 2) 3
    linarith only [hb, pow_nonneg ha 3]
  rw [max_eq_right h']
  linarith only [pow_nonneg ha 3]

variable {X : Type*} [MeasurableSpace X] (μ : ProbabilityMeasure X) (r : X → ℕ)

def rowSet (i k : ℕ) : Set X := {x | i ≤ r x ∧ r x = k}

def beforeSet (i k : ℕ) : Set X := {x | i ≤ r x ∧ r x < k}

def atom (i k : ℕ) : ℝ := (μ : Measure X).real (rowSet r i k)

def before (i k : ℕ) : ℝ := (μ : Measure X).real (beforeSet r i k)

def center (i k : ℕ) : ℝ := before μ r i k + atom μ r i k / 2

theorem rowSet_measurable (hr : Measurable r) (i k : ℕ) :
    MeasurableSet (rowSet r i k) :=
  (measurableSet_le measurable_const hr).inter (measurableSet_eq_fun hr measurable_const)

theorem beforeSet_measurable (hr : Measurable r) (i k : ℕ) :
    MeasurableSet (beforeSet r i k) :=
  (measurableSet_le measurable_const hr).inter (measurableSet_lt hr measurable_const)

theorem before_step (hr : Measurable r) (i k : ℕ) :
    before μ r i (k+1) = before μ r i k + atom μ r i k := by
  have he : beforeSet r i (k+1) = beforeSet r i k ∪ rowSet r i k := by
    ext x
    simp only [beforeSet, rowSet, Set.mem_setOf_eq, Set.mem_union]
    omega
  have hdis : Disjoint (beforeSet r i k) (rowSet r i k) := by
    exact Set.disjoint_left.mpr fun _ h h' => h.2.ne h'.2
  unfold before atom
  rw [he, measureReal_union hdis (rowSet_measurable r hr i k)]

theorem prefix_telescope (N : ℕ) (f g : ℕ → ℝ) {C : ℝ}
    (h : ∀ k, C * f k ≤ g k - g (k+1)) :
    C * (∑ k ∈ range N, f k) ≤ g 0 - g N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add]
    linarith only [ih, h n]

theorem midpoint_sum_linear (hr : Measurable r) (i N : ℕ) (t : ℝ) :
    (∑ k ∈ range N, atom μ r i k * max 0 (t - center μ r i k)) ≤ (max 0 t)^2 / 2 := by
  let g := fun k => (max 0 (t - before μ r i k))^2
  have h (k : ℕ) : 2 * (atom μ r i k * max 0 (t - center μ r i k)) ≤ g k - g (k+1) := by
    dsimp only [g, center]
    rw [before_step μ r hr, ← sub_sub, ← sub_sub, ← mul_assoc]
    exact midpoint_linear (show 0 ≤ atom μ r i k from ENNReal.toReal_nonneg) _
  have hu := prefix_telescope N _ _ h
  have h0 : g 0 ≤ (max 0 t)^2 :=
    pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl
      (sub_le_self _ (show 0 ≤ before μ r i 0 from ENNReal.toReal_nonneg))) _
  have hN : 0 ≤ g N := sq_nonneg _
  linarith only [hu, h0, hN]

theorem midpoint_sum_square (hr : Measurable r) (i N : ℕ) (t : ℝ) :
    (∑ k ∈ range N, atom μ r i k * (max 0 (t - center μ r i k))^2) ≤ (max 0 t)^3 / 3 := by
  let g := fun k => (max 0 (t - before μ r i k))^3
  have h (k : ℕ) : 3 * (atom μ r i k * (max 0 (t - center μ r i k))^2) ≤ g k - g (k+1) := by
    dsimp only [g, center]
    rw [before_step μ r hr, ← sub_sub, ← sub_sub, ← mul_assoc]
    exact midpoint_square (show 0 ≤ atom μ r i k from ENNReal.toReal_nonneg) _
  have hu := prefix_telescope N _ _ h
  have h0 : g 0 ≤ (max 0 t)^3 :=
    pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl
      (sub_le_self _ (show 0 ≤ before μ r i 0 from ENNReal.toReal_nonneg))) _
  have hN : 0 ≤ g N := pow_nonneg (le_max_left _ _) _
  linarith only [hu, h0, hN]

theorem integral_rank (hr : Measurable r) (i : ℕ) {N : ℕ} (hN : ∀ x, r x < N)
    (f : ℕ → ℝ) :
    (∫ x, if i ≤ r x then f (r x) else 0 ∂(μ : Measure X)) =
      ∑ k ∈ range N, atom μ r i k * f k := by
  classical
  let v (k : ℕ) (x : X) := bit (rowSet r i k) x * f k
  have he (x : X) : (if i ≤ r x then f (r x) else 0) =
      ∑ k ∈ range N, v k x := by
    rw [sum_eq_single_of_mem (r x) (mem_range.mpr (hN x))]
    · simp [v, bit, Set.indicator, rowSet]
    · intro k _ hk
      have h : x ∉ rowSet r i k := fun hx => hk hx.2.symm
      dsimp only [v]
      rw [bit, Set.indicator_of_notMem h, zero_mul]
  have hi (k : ℕ) : Integrable (v k) (μ : Measure X) :=
    ((integrable_const _).indicator (rowSet_measurable r hr i k)).mul_const _
  simp_rw [he]
  rw [integral_finset_sum _ (fun k _ => hi k)]
  apply sum_congr rfl
  intro k _
  unfold v atom
  rw [integral_mul_const, bit_mass (rowSet_measurable r hr i k)]

def endpoint (i : ℕ) (t : ℝ) (z : X × X) : ℝ :=
  if i ≤ r z.1 then
    if i ≤ r z.2 then max 0 (t - center μ r i (r z.1) - center μ r i (r z.2)) else 0
  else 0

theorem endpoint_nonneg (i : ℕ) (t : ℝ) (z : X × X) : 0 ≤ endpoint μ r i t z := by
  unfold endpoint
  split_ifs <;> first | exact le_max_left _ _ | exact le_rfl

theorem center_nonneg (i k : ℕ) : 0 ≤ center μ r i k :=
  add_nonneg ENNReal.toReal_nonneg (div_nonneg ENNReal.toReal_nonneg (by norm_num))

theorem endpoint_test (hr : Measurable r) (i : ℕ) (t : ℝ) :
    Test (endpoint μ r i t) := by
  let f := fun z : ℕ × ℕ => if i ≤ z.1 then
    if i ≤ z.2 then max 0 (t - center μ r i z.1 - center μ r i z.2) else 0
    else 0
  have hm : Measurable (endpoint μ r i t) := (measurable_of_countable f).comp
    ((hr.comp measurable_fst).prodMk (hr.comp measurable_snd))
  intro ν _
  apply bounded_integrable hm (endpoint_nonneg μ r i t) (b := max 0 t) _ ν
  intro z
  unfold endpoint
  split_ifs
  · exact max_le_max le_rfl ((sub_le_self _ (center_nonneg μ r i _)).trans
      (sub_le_self _ (center_nonneg μ r i _)))
  · exact le_max_left _ _
  · exact le_max_left _ _

theorem endpoint_integral (hr : Measurable r) (i : ℕ) {N : ℕ} (hN : ∀ x, r x < N)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ z, endpoint μ r i t z ∂(μ : Measure X).prod (μ : Measure X)) ≤ t^3 / 6 := by
  have hj (k : ℕ) := integral_rank μ r hr i hN
    (fun l => max 0 (t - center μ r i k - center μ r i l))
  let g := fun k => ∑ l ∈ range N, atom μ r i l * max 0 (t - center μ r i k - center μ r i l)
  have he (x : X) : (∫ y, endpoint μ r i t (x,y) ∂(μ : Measure X)) =
      if i ≤ r x then g (r x) else 0 := by
    by_cases h : i ≤ r x
    · simp only [endpoint, if_pos h]
      exact hj (r x)
    · simp [endpoint, h]
  rw [integral_prod _ (endpoint_test μ r hr i t _)]
  simp_rw [he]
  rw [integral_rank μ r hr i hN g]
  have hsum := midpoint_sum_square μ r hr i N t
  rw [max_eq_right ht] at hsum
  calc
    _ ≤ ∑ k ∈ range N, atom μ r i k * (max 0 (t - center μ r i k))^2 / 2 := by
      apply sum_le_sum
      intro k _
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (midpoint_sum_linear μ r hr i N _)
        ENNReal.toReal_nonneg
    _ ≤ _ := by rw [← sum_div]; linarith only [hsum]

end LinearRate
