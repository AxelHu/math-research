import LinearRate.Flux

/-! Reindexing the right ends reverses the cuts. Extending the sum by
zero at the boundary gives the exact square of the rank flux. -/

noncomputable section

namespace LinearRate

open AnalyticSpectrum.Uncross MeasureTheory Finset

variable {X : Type*} [Lattice X] (D : Dimension X)

variable [OrderTop X]

theorem reaches_inside (i : ℕ) (z : X × X) (h : z ∈ reaches D i) :
    i ∈ indices D := by
  have ht := dim_lt_top_succ D (z.1 ⊔ z.2)
  have hm := D.modular z.1 z.2
  have hi := h.1
  obtain ⟨h1, h2⟩ := reaches_inputs D i z h
  rw [indices, mem_Ico]
  omega

theorem ends_inside (i : ℕ) (z : X × X) (h : z ∈ ends D i) :
    i ∈ indices D := by
  have ht := dim_lt_top_succ D (z.1 ⊔ z.2)
  have hm := D.modular z.1 z.2
  have hi := h.1
  obtain ⟨h1, h2⟩ := ends_inputs D i z h
  rw [indices, mem_Ico]
  unfold reverseRank at hi h1 h2
  omega

theorem reflect_twice {i : ℕ} (hi : i ∈ range (D.dim ⊤ + 2)) :
    reflect D (reflect D i) = i := by
  rw [mem_range] at hi
  unfold reflect
  omega

theorem reflect_sum (f : ℕ → ℝ) :
    (∑ i ∈ range (D.dim ⊤ + 2), f i) =
      ∑ i ∈ range (D.dim ⊤ + 2), f (reflect D i) := by
  have hh (i : ℕ) : reflect D i ∈ range (D.dim ⊤ + 2) := by
    rw [mem_range, reflect]
    omega
  symm
  refine sum_bij (fun i _ => reflect D i) (fun i _ => hh i) ?_ ?_ (fun _ _ => rfl)
  · intro i hi j hj h
    change reflect D i = reflect D j at h
    rw [← reflect_twice D hi, ← reflect_twice D hj, h]
  intro j hj
  exact ⟨_, hh j, reflect_twice D hj⟩

variable [MeasurableSpace X] (op : Operations X) (μ : ProbabilityMeasure X)

theorem full_sum (E : ℕ → Set (X × X)) (h : ∀ i z, z ∈ E i → i ∈ indices D)
    (f : ℕ → ℝ → ℝ) (hf : ∀ i, f i 0 = 0) :
    (∑ i ∈ indices D, f i ((pairLaw μ).real (E i))) =
      ∑ i ∈ range (D.dim ⊤ + 2), f i ((pairLaw μ).real (E i)) := by
  apply sum_subset
  · intro i hi
    rw [indices, mem_Ico] at hi
    rw [mem_range]
    omega
  intro i _ hi
  have he : E i = ∅ := Set.eq_empty_of_forall_notMem fun z hz => hi (h i z hz)
  rw [he, measureReal_empty, hf]

theorem energy_eq :
    (∑ i ∈ indices D, (pairLaw μ).real (reaches D i) * flux D μ i) -
      (∑ j ∈ indices D, (pairLaw μ).real (ends D j) * flux D μ (reflect D j)) =
      energy D μ := by
  rw [full_sum D μ _ (reaches_inside D) (fun i x => x * flux D μ i) (fun _ => zero_mul _),
    full_sum D μ _ (ends_inside D) (fun i x => x * flux D μ (reflect D i)) (fun _ => zero_mul _),
    reflect_sum D (fun i => (pairLaw μ).real (ends D i) * flux D μ (reflect D i)),
    ← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  rw [reflect_twice D hi, ← sub_mul, sq]
  rfl

theorem energy_le : energy D μ ≤ sideSquare D μ (reaches D) + sideSquare D μ (ends D) := by
  unfold sideSquare
  rw [full_sum D μ _ (reaches_inside D) (fun _ x => x^2) (by simp),
    full_sum D μ _ (ends_inside D) (fun _ x => x^2) (by simp),
    reflect_sum D (fun i => (pairLaw μ).real (ends D i)^2), ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  unfold flux
  have hp : 0 ≤ (pairLaw μ).real (reaches D i) := ENNReal.toReal_nonneg
  have hq : 0 ≤ (pairLaw μ).real (ends D (reflect D i)) := ENNReal.toReal_nonneg
  linarith only [mul_nonneg hp hq]

theorem side_integral (E : ℕ → Set (X × X)) (he : ∀ i, MeasurableSet (E i))
    (f : ℕ → ℝ) :
    (∫ z, ∑ i ∈ indices D, bit (E i) z * f i ∂pairLaw μ) =
      ∑ i ∈ indices D, (pairLaw μ).real (E i) * f i := by
  have hi (i : ℕ) : Integrable (fun z => bit (E i) z * f i) (pairLaw μ) :=
    ((integrable_const _).indicator (he i)).mul_const _
  rw [integral_finset_sum _ (fun i _ => hi i)]
  apply sum_congr rfl
  intro i _
  rw [integral_mul_const, bit_mass (he i)]

theorem charge_energy (hd : Measurable D.dim) :
    2 * (totalCharge D μ μ - totalCharge D μ (op.uncross μ)) = energy D μ := by
  have hi (ν : ProbabilityMeasure X) :
      Integrable (fun z => ∑ i ∈ indices D, charge D ν i z) (pairLaw μ) :=
    integrable_finset_sum _ fun i _ => charge_test D op ν hd i _
  have hl (i : ℕ) : Integrable (fun z => bit (reaches D i) z * flux D μ i) (pairLaw μ) :=
    ((integrable_const _).indicator (reaches_measurable D op hd i)).mul_const _
  have hr (i : ℕ) : Integrable (fun z => bit (ends D i) z * flux D μ (reflect D i)) (pairLaw μ) :=
    ((integrable_const _).indicator (ends_measurable D op hd i)).mul_const _
  unfold totalCharge
  rw [← integral_sub (hi μ) (hi (op.uncross μ)), ← integral_const_mul]
  simp_rw [sum_charge_flux D op μ hd]
  rw [integral_sub (integrable_finset_sum _ (fun i _ => hl i))
      (integrable_finset_sum _ (fun i _ => hr i)),
    side_integral D μ _ (reaches_measurable D op hd) (flux D μ),
    side_integral D μ _ (ends_measurable D op hd) (fun j => flux D μ (reflect D j))]
  exact energy_eq D μ

end LinearRate
