import ChainDynamics.Rate

/-! The probability of crossing against any fixed point decreases.
Consequently the probability of crossing in a fresh independent pair
is nonincreasing, and each individual update costs O(1/(n+1)^2). -/

noncomputable section

namespace AnalyticSpectrum.Uncross

open MeasureTheory Finset Filter

variable {X : Type*} [Lattice X] [MeasurableSpace X]

omit [MeasurableSpace X] in
theorem neighbor_submodular (z : X) : Submodular (bit (neighbors Set.univ z)) := by
  let g := bit (neighbors Set.univ z)
  have hz (x : X) (h : z ≤ x ∨ x ≤ z) : g x = 0 :=
    Set.indicator_of_notMem (show x ∉ neighbors Set.univ z from fun he => he.2 h) _
  have ho (x : X) (h : ¬(z ≤ x ∨ x ≤ z)) : g x = 1 :=
    Set.indicator_of_mem (show x ∈ neighbors Set.univ z from ⟨trivial, h⟩) _
  have hle (x : X) : g x ≤ 1 := by
    by_cases h : z ≤ x ∨ x ≤ z
    · rw [hz x h]
      exact zero_le_one
    · exact (ho x h).le
  intro x y
  change g (x ⊓ y) + g (x ⊔ y) ≤ g x + g y
  by_cases hx : z ≤ x ∨ x ≤ z
  · rw [hz x hx]
    by_cases hy : z ≤ y ∨ y ≤ z
    · rw [hz y hy]
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · rw [hz _ (Or.inl (le_inf hx hy)), hz _ (Or.inl (hx.trans le_sup_left))]
      · rw [hz _ (Or.inr (inf_le_right.trans hy)), hz _ (Or.inl (hx.trans le_sup_left))]
      · rw [hz _ (Or.inr (inf_le_left.trans hx)), hz _ (Or.inl (hy.trans le_sup_right))]
      · rw [hz _ (Or.inr (inf_le_left.trans hx)), hz _ (Or.inr (sup_le hx hy))]
    · rw [ho y hy]
      rcases hx with hx | hx
      · rw [hz _ (Or.inl (hx.trans le_sup_left)), add_zero, zero_add]
        exact hle _
      · rw [hz _ (Or.inr (inf_le_left.trans hx)), zero_add, zero_add]
        exact hle _
  · rw [ho x hx]
    by_cases hy : z ≤ y ∨ y ≤ z
    · rw [hz y hy]
      rcases hy with hy | hy
      · rw [hz _ (Or.inl (hy.trans le_sup_right)), add_zero, add_zero]
        exact hle _
      · rw [hz _ (Or.inr (inf_le_right.trans hy)), zero_add, add_zero]
        exact hle _
    · rw [ho y hy]
      exact add_le_add (hle _) (hle _)

variable (op : Operations X) (μ : ProbabilityMeasure X)

theorem degree_test (hm : MeasurableSet (crossings X)) : Test (degree μ Set.univ) := by
  intro ξ _
  apply bounded_integrable (degree_measurable μ hm MeasurableSet.univ) (degree_nonneg μ)
    (b := 1) _ ξ
  intro x
  have hu := measureReal_mono (μ := (μ : Measure X)) (Set.subset_univ (neighbors Set.univ x))
  simpa only [degree, measureReal_def, measure_univ, ENNReal.toReal_one] using hu

theorem degree_submodular (hm : MeasurableSet (crossings X)) :
    Submodular (degree μ Set.univ) := by
  let f := fun x : X => bit (neighbors Set.univ x)
  have hs (x : X) := neighbors_measurable hm MeasurableSet.univ x
  have hi (x : X) : Integrable (f x) (μ : Measure X) := (integrable_const _).indicator (hs x)
  have he (x y : X) : f x y = f y x := by
    have h : (x, y) ∈ crossings X ↔ (y, x) ∈ crossings X := not_congr or_comm
    by_cases hxy : (x, y) ∈ crossings X
    · simp [f, bit, neighbors, hxy, h.mp hxy]
    · simp [f, bit, neighbors, hxy, mt h.mpr hxy]
  intro x y
  have h (z : X) : f (x ⊓ y) z + f (x ⊔ y) z ≤ f x z + f y z := by
    rw [he _ z, he _ z, he x z, he y z]
    exact neighbor_submodular z x y
  have hle := integral_mono ((hi _).add (hi _)) ((hi _).add (hi _))
    (show f (x ⊓ y) + f (x ⊔ y) ≤ f x + f y from h)
  simp only [Pi.add_apply] at hle
  rw [integral_add (hi _) (hi _), integral_add (hi _) (hi _)] at hle
  simp only [f, bit_mass (hs _)] at hle
  exact hle

namespace Operations

theorem degree_decreases (hm : MeasurableSet (crossings X)) :
    degree (op.uncross μ) Set.univ ≤ degree μ Set.univ := by
  intro z
  have hs := neighbors_measurable hm MeasurableSet.univ z
  have hi : Test (bit (neighbors Set.univ z)) := fun _ _ => (integrable_const _).indicator hs
  have h := op.integral_le μ hi (neighbor_submodular z)
  rw [bit_mass hs, bit_mass hs] at h
  exact h

theorem crossing_antitone (hm : MeasurableSet (crossings X)) :
    Antitone (op.crossingProbability μ) := by
  apply antitone_nat_of_succ_le
  intro n
  let ξ := op.iterate μ n
  have h₁ := integral_mono (degree_integrable (op.uncross ξ) hm MeasurableSet.univ)
    (degree_test ξ hm (op.uncross ξ : Measure X)) (op.degree_decreases ξ hm)
  have h₂ := op.integral_le ξ (degree_test ξ hm) (degree_submodular ξ hm)
  unfold crossingProbability
  rw [iterate_succ, ← crossingMass_univ _ hm, ← crossingMass_univ _ hm]
  unfold crossingMass
  rw [Measure.restrict_univ, Measure.restrict_univ]
  exact h₁.trans h₂

theorem event_movement (n : ℕ) (U : Set X) :
    |(op.iterate μ (n + 1) : Measure X).real U - (op.iterate μ n : Measure X).real U| ≤
      op.crossingProbability μ n := by
  rw [iterate_succ]
  let ξ := op.iterate μ n
  haveI := op.incoming_finite ξ
  have he := congrArg (fun m : Measure X => m.real U) (op.balance ξ)
  dsimp only at he
  rw [measureReal_add_apply, measureReal_add_apply] at he
  have hA := measureReal_mono (μ := outgoing ξ) (Set.subset_univ U)
  have hB := measureReal_mono (μ := incoming ξ) (Set.subset_univ U)
  have ha : (outgoing ξ).real Set.univ = op.crossingProbability μ n := by
    rw [measureReal_def, outgoing_mass]
    rfl
  have hb : (incoming ξ).real Set.univ = op.crossingProbability μ n := by
    rw [measureReal_def, op.incoming_mass]
    rfl
  rw [ha] at hA
  rw [hb] at hB
  have hn (m : Measure X) : 0 ≤ m.real U := ENNReal.toReal_nonneg
  change |(op.uncross ξ : Measure X).real U - (ξ : Measure X).real U| ≤ _
  rw [abs_le]
  constructor <;> linarith only [hA, hB, he, hn (incoming ξ), hn (outgoing ξ)]

end Operations

namespace Dimension

variable [OrderTop X] (D : Dimension X)

theorem crossing_rate (hd : Measurable D.dim) (n : ℕ) :
    op.crossingProbability μ n ≤ 4 * D.rateConstant / ((n : ℝ) + 1) ^ 2 := by
  let k := n / 2
  have hmono := op.crossing_antitone μ (D.measurable_crossings op hd)
  have hsum := (summable_nat_add_iff k).mpr (D.summable_crossing op μ hd)
  have hle : ((k : ℝ) + 1) * op.crossingProbability μ n ≤ op.remaining μ k := by
    calc
      _ = ∑ _i ∈ range (k + 1), op.crossingProbability μ n := by
        rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      _ ≤ ∑ i ∈ range (k + 1), op.crossingProbability μ (i + k) := by
        apply sum_le_sum
        intro i hi
        apply hmono
        have := mem_range.mp hi
        unfold k at *
        omega
      _ ≤ _ := hsum.sum_le_tsum _ (fun i _ => op.crossing_nonneg μ (i + k))
  have hbound := (le_div_iff₀ (by positivity)).mp (hle.trans (D.remaining_rate op μ hd k))
  have hr : (n : ℝ) + 1 ≤ 2 * ((k : ℝ) + 1) := by
    exact_mod_cast (show n + 1 ≤ 2 * (k + 1) by unfold k; omega)
  have hsq := pow_le_pow_left₀ (show 0 ≤ (n : ℝ) + 1 by positivity) hr 2
  rw [le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left hsq (op.crossing_nonneg μ n)).trans
    (by linarith only [hbound])

theorem movement_rate (hd : Measurable D.dim) (n : ℕ) (U : Set X) :
    |(op.iterate μ (n + 1) : Measure X).real U - (op.iterate μ n : Measure X).real U| ≤
      4 * D.rateConstant / ((n : ℝ) + 1) ^ 2 :=
  (op.event_movement μ n U).trans (D.crossing_rate op μ hd n)

end Dimension

end AnalyticSpectrum.Uncross
