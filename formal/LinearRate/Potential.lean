import LinearRate.Charges

/-! The deficit is separately submodular. Integrating its pointwise slack
bounds the mass of all the charged intervals in one uncrossing step. -/

noncomputable section

namespace LinearRate

open AnalyticSpectrum.Uncross MeasureTheory Finset

variable {X : Type*} [Lattice X] (D : Dimension X)

variable [MeasurableSpace X] (op : Operations X) (μ : ProbabilityMeasure X)

def average (x : X) : ℝ := ∫ y, deficit D x y ∂(μ : Measure X)

def potential : ℝ := ∫ x, average D μ x ∂(μ : Measure X)

include op in
theorem joint_deficit (hd : Measurable D.dim) :
    Measurable (fun z : X × X => deficit D z.1 z.2) := by
  have h : Measurable (lower D) := (hd.comp measurable_fst).min (hd.comp measurable_snd)
  have h' : Measurable (fun z => (lower D z : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp h
  exact h'.sub ((D.rankR_measurable hd).comp op.meet)

variable [OrderTop X]

include op in
theorem row_test (hd : Measurable D.dim) (x : X) : Test (deficit D x) := by
  intro ν _
  have hp : Measurable (fun y : X => (x, y)) := measurable_const.prodMk measurable_id
  have hf := (joint_deficit D op hd).comp hp
  have hfun : (fun z : X × X => deficit D z.1 z.2) ∘ (fun y => (x, y)) = deficit D x := by
    funext y
    rfl
  rw [hfun] at hf
  exact bounded_integrable hf (deficit_nonneg D x) (deficit_le D x) ν

omit [OrderTop X] in
theorem average_nonneg (x : X) : 0 ≤ average D μ x :=
  integral_nonneg (deficit_nonneg D x)

include op in
theorem average_le (hd : Measurable D.dim) (x : X) :
    average D μ x ≤ ((D.dim ⊤ - 1 : ℕ) : ℝ) := by
  have h := integral_mono (row_test D op hd x (μ : Measure X))
    (integrable_const ((D.dim ⊤ - 1 : ℕ) : ℝ)) (deficit_le D x)
  simpa only [integral_const, probReal_univ, one_smul] using h

include op in
theorem average_test (hd : Measurable D.dim) : Test (average D μ) := by
  have hm : Measurable (average D μ) :=
    (joint_deficit D op hd).stronglyMeasurable.integral_prod_right'.measurable
  intro ν _
  exact bounded_integrable hm (average_nonneg D μ) (average_le D op μ hd) ν

omit [OrderTop X] in
theorem potential_nonneg : 0 ≤ potential D μ :=
  integral_nonneg (average_nonneg D μ)

include op in
theorem potential_le (hd : Measurable D.dim) : potential D μ ≤ ((D.dim ⊤ - 1 : ℕ) : ℝ) := by
  have h := integral_mono (average_test D op μ hd (μ : Measure X))
    (integrable_const ((D.dim ⊤ - 1 : ℕ) : ℝ)) (average_le D op μ hd)
  simpa only [integral_const, probReal_univ, one_smul] using h

include op in
theorem potential_eq (hd : Measurable D.dim) :
    potential D μ = ∫ z, deficit D z.1 z.2 ∂(μ : Measure X).prod (μ : Measure X) := by
  have hi := bounded_integrable (joint_deficit D op hd)
    (fun z => deficit_nonneg D z.1 z.2) (fun z => deficit_le D z.1 z.2)
    ((μ : Measure X).prod (μ : Measure X))
  exact (integral_prod _ hi).symm

include op in
theorem crossing_le (hd : Measurable D.dim) :
    ((μ : Measure X).prod (μ : Measure X)).real (crossings X) ≤ potential D μ := by
  have hi := bounded_integrable (joint_deficit D op hd)
    (fun z => deficit_nonneg D z.1 z.2) (fun z => deficit_le D z.1 z.2)
    ((μ : Measure X).prod (μ : Measure X))
  rw [potential_eq D op μ hd, ← bit_mass (D.measurable_crossings op hd)]
  exact integral_mono ((integrable_const _).indicator (D.measurable_crossings op hd))
    hi (deficit_crossing D)

include op in
theorem average_uncross_le (hd : Measurable D.dim) :
    average D (op.uncross μ) ≤ average D μ := by
  intro x
  have hs : Submodular (deficit D x) := by
    intro y z
    rw [deficit_comm D x (y ⊓ z), deficit_comm D x (y ⊔ z),
      deficit_comm D x y, deficit_comm D x z]
    exact deficit_submodular D x y z
  exact op.integral_le μ (row_test D op hd x) hs

include op in
theorem average_slack (hd : Measurable D.dim) (z : X × X) :
    ∑ i ∈ indices D, charge D μ i z ≤ -change (average D μ) z := by
  have hi (i : ℕ) : Integrable (level D i z) (μ : Measure X) :=
    ((integrable_const _).indicator
      (interval_measurable D hd i (D.dim z.1 + D.dim z.2))).const_mul (bit (reaches D i) z)
  have hv (x : X) := row_test D op hd x (μ : Measure X)
  have hs (x y : X) : Integrable (fun a => deficit D x a + deficit D y a) (μ : Measure X) :=
    (hv x).add (hv y)
  have h : (∫ x, ∑ i ∈ indices D, level D i z x ∂(μ : Measure X)) ≤
      ∫ x, (deficit D z.1 x + deficit D z.2 x) -
        (deficit D (z.1 ⊓ z.2) x + deficit D (z.1 ⊔ z.2) x) ∂(μ : Measure X) := by
    apply integral_mono (integrable_finset_sum (indices D) (fun i _ => hi i))
      (((hv _).add (hv _)).sub ((hv _).add (hv _)))
    intro x
    change ∑ i ∈ indices D, level D i z x ≤
      (deficit D z.1 x + deficit D z.2 x) -
        (deficit D (z.1 ⊓ z.2) x + deficit D (z.1 ⊔ z.2) x)
    rw [count_layer D z x]
    unfold change deficit
    linarith only [meet_super D z.1 z.2 x]
  rw [integral_finset_sum _ (fun i _ => hi i),
    integral_sub (hs _ _) (hs _ _),
    integral_add (hv _) (hv _), integral_add (hv _) (hv _)] at h
  simp_rw [charge_eq D μ hd] at h
  rw [change, neg_sub]
  exact h

include op in
theorem potential_tangent (hd : Measurable D.dim) {t : ℝ} (ht : 0 ≤ t) :
    t * potential D μ - ((D.dim ⊤ - 1 : ℕ) : ℝ) * (t^3 / 3) ≤
      2 * (potential D μ - potential D (op.uncross μ)) := by
  let ρ := (μ : Measure X).prod (μ : Measure X)
  have hg (i : ℕ) : Integrable (bit (reaches D i)) ρ :=
    (integrable_const _).indicator (reaches_measurable D op hd i)
  have hc (i : ℕ) := charge_test D op μ hd i ρ
  have hv : (∑ i ∈ indices D, ∫ z, bit (reaches D i) z ∂ρ) = potential D μ := by
    rw [← integral_finset_sum _ (fun i _ => hg i), potential_eq D op μ hd]
    simp_rw [count_reaches D]
    rfl
  have h0 : t * potential D μ - ((D.dim ⊤ - 1 : ℕ) : ℝ) * (t^3 / 3) ≤
      ∑ i ∈ indices D, ∫ z, charge D μ i z ∂ρ := by
    rw [← hv, ← card_indices D, ← nsmul_eq_mul, ← sum_const, mul_sum, ← sum_sub_distrib]
    exact sum_le_sum (fun i _ => charge_tangent D op μ hd i ht)
  obtain ⟨hi, he⟩ := op.change_formula μ (average_test D op μ hd)
  have h1 := integral_mono (integrable_finset_sum (indices D) (fun i _ => hc i)) hi.neg
    (show (fun z => ∑ i ∈ indices D, charge D μ i z) ≤ -change (average D μ)
      from average_slack D op μ hd)
  change (∫ z, ∑ i ∈ indices D, charge D μ i z ∂ρ) ≤
    ∫ z, -change (average D μ) z ∂ρ at h1
  rw [integral_finset_sum _ (fun i _ => hc i), integral_neg] at h1
  have h2 := integral_mono (average_test D op (op.uncross μ) hd (op.uncross μ : Measure X))
    (average_test D op μ hd (op.uncross μ : Measure X)) (average_uncross_le D op μ hd)
  unfold potential at *
  dsimp only [ρ] at *
  linarith only [h0, h1, h2, he]

end LinearRate
