import LinearRate.Convex
import LinearRate.Decrement

/-! A cut sees at most one of the two endpoint events. We retain the
signed flux at each cut instead of bounding the two losses separately. -/

noncomputable section

namespace LinearRate

open AnalyticSpectrum.Uncross MeasureTheory Finset

variable {X : Type*} [Lattice X] (D : Dimension X)

variable [OrderTop X]

def cuts : Finset ℕ := Icc 1 (D.dim ⊤)

theorem card_cuts : #(cuts D) = D.dim ⊤ := by
  rw [cuts, Nat.card_Icc]
  omega

theorem cut_disjoint (i : ℕ) : Disjoint (reaches D i) (ends D (reflect D i)) := by
  apply Set.disjoint_left.mpr
  intro z h1 h2
  have ht := dim_lt_top_succ D z.1
  have ha := (reaches_inputs D i z h1).1
  have hb := (ends_inputs D _ z h2).1
  unfold reverseRank reflect at hb
  omega

variable [MeasurableSpace X] (op : Operations X) (μ : ProbabilityMeasure X)

def leftMass (i : ℕ) := (pairLaw μ).real (reaches D i)
def rightMass (i : ℕ) := (pairLaw μ).real (ends D (reflect D i))
def cutMass (i : ℕ) := leftMass D μ i + rightMass D μ i

omit [OrderTop X] in
theorem left_nonneg (i : ℕ) : 0 ≤ leftMass D μ i := ENNReal.toReal_nonneg
theorem right_nonneg (i : ℕ) : 0 ≤ rightMass D μ i := ENNReal.toReal_nonneg

theorem cut_nonneg (i : ℕ) : 0 ≤ cutMass D μ i :=
  add_nonneg (left_nonneg D μ i) (right_nonneg D μ i)

include op in
theorem cut_le (hd : Measurable D.dim) (i : ℕ) : cutMass D μ i ≤ 1 := by
  unfold cutMass leftMass rightMass
  rw [← measureReal_union (cut_disjoint D i) (ends_measurable D op hd _)]
  exact (measureReal_mono (μ := pairLaw μ) (Set.subset_univ _)).trans_eq probReal_univ

theorem restrict_cuts (f : ℝ → ℝ → ℝ) (hf : f 0 0 = 0) :
    (∑ i ∈ cuts D, f (leftMass D μ i) (rightMass D μ i)) =
      ∑ i ∈ range (D.dim ⊤ + 2), f (leftMass D μ i) (rightMass D μ i) := by
  apply sum_subset
  · intro i hi
    rw [cuts, mem_Icc] at hi
    rw [mem_range]
    omega
  intro i _ hi
  rw [cuts, mem_Icc] at hi
  have he : reaches D i = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro z hz
    have hh := reaches_inside D i z hz
    rw [indices, mem_Ico] at hh
    omega
  have he' : ends D (reflect D i) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro z hz
    have hh := ends_inside D _ z hz
    rw [indices, mem_Ico, reflect] at hh
    omega
  rw [leftMass, rightMass, he, he', measureReal_empty, hf]

include op in
theorem endpoint_total (hd : Measurable D.dim) (E : ℕ → Set (X × X))
    (he : ∀ i, MeasurableSet (E i)) (hi : ∀ i z, z ∈ E i → i ∈ indices D)
    (hc : ∀ z, ∑ i ∈ indices D, bit (E i) z = deficit D z.1 z.2) :
    (∑ i ∈ range (D.dim ⊤ + 2), (pairLaw μ).real (E i)) = potential D μ := by
  have hh := side_integral D μ E he (fun _ => 1)
  simp only [mul_one, hc] at hh
  rw [← full_sum D μ E hi (fun _ x => x) (fun _ => rfl),
    ← hh, potential_eq D op μ hd]
  rfl

include op in
theorem sum_cuts (hd : Measurable D.dim) :
    (∑ i ∈ cuts D, cutMass D μ i) = 2 * potential D μ := by
  unfold cutMass
  rw [restrict_cuts D μ (· + ·) (by simp), sum_add_distrib]
  have hl := endpoint_total D op μ hd _ (reaches_measurable D op hd)
    (reaches_inside D) (count_reaches D)
  have hr := endpoint_total D op μ hd _ (ends_measurable D op hd)
    (ends_inside D) (count_ends D)
  rw [reflect_sum D (fun i => (pairLaw μ).real (ends D i))] at hr
  exact (congrArg₂ (· + ·) hl hr).trans (two_mul _).symm

include op in
theorem twice_potential_le (hd : Measurable D.dim) :
    2 * potential D μ ≤ (D.dim ⊤ : ℝ) := by
  rw [← sum_cuts D op μ hd]
  refine (sum_le_sum (s := cuts D) (fun i _ => cut_le D op μ hd i)).trans_eq ?_
  rw [sum_const, card_cuts, nsmul_eq_mul, mul_one]

def endpointFloor (a : ℝ) : ℝ := 2 * Real.sqrt 2 / 3 * (a * Real.sqrt a)

omit [OrderTop X] [Lattice X] in
theorem optimize_event (r : X → ℕ) (i : ℕ) (E : Set (X × X))
    (hr : Measurable r) {N : ℕ} (hN : ∀ x, r x < N)
    (he : MeasurableSet E) (he' : ∀ z ∈ E, i ≤ r z.1 ∧ i ≤ r z.2) :
    endpointFloor ((pairLaw μ).real E) ≤ cost μ r i E := by
  let a := (pairLaw μ).real E
  let t := Real.sqrt 2 * Real.sqrt a
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have ht : 0 ≤ t := by unfold t; positivity
  have heq : t^2 = 2*a := by
    rw [show t = Real.sqrt 2 * Real.sqrt a from rfl, mul_pow, Real.sq_sqrt ha,
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  refine le_trans (le_of_eq ?_) (cost_tangent μ r i E hr hN he he' ht)
  change endpointFloor a = t*a - t^3 / 6
  rw [pow_succ t 2, heq]
  unfold endpointFloor t
  ring

theorem side_floor (r : X → ℕ) (E : ℕ → Set (X × X))
    (hr : Measurable r) {N : ℕ} (hN : ∀ x, r x < N)
    (he : ∀ i, MeasurableSet (E i)) (hi : ∀ i z, z ∈ E i → i ∈ indices D)
    (he' : ∀ i z, z ∈ E i → i ≤ r z.1 ∧ i ≤ r z.2) :
    (∑ i ∈ range (D.dim ⊤ + 2), endpointFloor ((pairLaw μ).real (E i))) ≤
      sideCost D μ r E := by
  rw [← full_sum D μ E hi (fun _ x => endpointFloor x) (by simp [endpointFloor])]
  exact sum_le_sum fun i _ => optimize_event μ r i _ hr hN (he i) (he' i)

theorem local_cost_bound (hd : Measurable D.dim) :
    (∑ i ∈ cuts D, localCost (leftMass D μ i) (rightMass D μ i)) ≤
      2 * (potential D μ - potential D (op.uncross μ)) := by
  have hl := side_floor D μ _ _ hd (dim_lt_top_succ D)
    (reaches_measurable D op hd) (reaches_inside D) (reaches_inputs D)
  have hr := side_floor D μ _ _ (reverseRank_measurable D hd) (reverseRank_lt D)
    (ends_measurable D op hd) (ends_inside D) (ends_inputs D)
  rw [reflect_sum D (fun i => endpointFloor ((pairLaw μ).real (ends D i)))] at hr
  have he (i : ℕ) : localCost (leftMass D μ i) (rightMass D μ i) =
      endpointFloor (leftMass D μ i) + endpointFloor (rightMass D μ i) - flux D μ i ^ 2 / 2 := by
    unfold localCost endpointFloor flux leftMass rightMass
    ring
  rw [restrict_cuts D μ localCost (by simp [localCost])]
  simp_rw [he]
  rw [sum_sub_distrib, sum_add_distrib, ← sum_div]
  have hh := add_le_add hl hr
  rw [sideCost_eq D op μ hd] at hh
  have hk := charge_energy D op μ hd
  unfold energy at hk
  unfold leftMass rightMass
  linarith only [hh, hk, two_replacements D op μ hd]

end LinearRate
