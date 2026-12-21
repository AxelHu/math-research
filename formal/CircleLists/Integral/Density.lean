import CircleLists.Integral.Square

/-! The empirical weights and the two-sided overlap budget. -/
noncomputable section
open MeasureTheory Finset
open scoped ComplexConjugate
namespace CircleLists.Integral

variable {I X : Type*} [Fintype I] [MeasurableSpace X]
  {μ : Measure X} [IsFiniteMeasure μ] {f : I → X → ℂ}

omit [IsFiniteMeasure μ] in
theorem density_meas (hf : ∀ i, Square μ (f i)) :
    Measurable (density f) := by
  unfold density
  exact measurable_const.add ((Finset.measurable_sum univ fun i _ =>
    (hf i).meas.norm.pow_const (2 : ℕ)).div_const _)

theorem density_integrable (hf : ∀ i, Square μ (f i)) :
    Integrable (density f) μ :=
  (integrable_const (1 : ℝ)).add
    ((integrable_finset_sum _ fun i _ => (hf i).sq).div_const _)

theorem density_total [Nonempty I] (hm : μ.real Set.univ ≤ 1)
    (hf : ∀ i, Square μ (f i))
    (hu : ∑ i, energy μ (f i) ≤ (Fintype.card I : ℝ)) :
    (∫ x, density f x ∂μ) ≤ 2 := by
  have hi : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  unfold density
  rw [integral_add (integrable_const _)
    ((integrable_finset_sum _ fun i _ => (hf i).sq).div_const _),
      integral_const, smul_eq_mul, mul_one, integral_div,
      integral_finset_sum _ (fun i _ => (hf i).sq)]
  unfold energy at hu
  linarith only [hm, (div_le_one hi).mpr hu]

theorem square_pair [Nonempty I] (hf : ∀ i, Square μ (f i)) (i j : I) :
    Square μ (pair f i j) := by
  have h : Measurable (pair f i j) :=
    ((hf i).meas.mul (Complex.continuous_conj.measurable.comp (hf j).meas)).div
      (density_meas hf).complex_ofReal
  refine ⟨h, Integrable.of_bound (h.norm.pow_const (2 : ℕ)).aestronglyMeasurable
    ((Fintype.card I : ℝ) ^ 2) (Filter.Eventually.of_forall fun x => ?_)⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖pair f i j x‖)]
  have he : ∑ l, ∑ k, ‖pair f l k x‖ ^ 2 ≤ (Fintype.card I : ℝ) ^ 2 := by
    simp only [pair_sq]
    exact normalized_sum f x
  exact le_trans (single_le_sum (f := fun k => ‖pair f i k x‖ ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ j)) ((single_le_sum (f :=
      fun l => ∑ k, ‖pair f l k x‖ ^ 2)
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i)).trans he)

theorem energy_sum [Nonempty I] (hm : μ.real Set.univ ≤ 1)
    (hf : ∀ i, Square μ (f i)) :
    ∑ i, ∑ j, energy μ (pair f i j) ≤ (Fintype.card I : ℝ) ^ 2 := by
  let F (i j : I) (x : X) := ‖pair f i j x‖ ^ 2
  have h (i j : I) : Integrable (F i j) μ := (square_pair hf i j).sq
  have ht (i : I) : Integrable (fun x => ∑ j, F i j x) μ :=
    integrable_finset_sum _ fun j _ => h i j
  calc
    _ = ∫ x, ∑ i, ∑ j, F i j x ∂μ := by
      rw [integral_finset_sum _ fun i _ => ht i]
      exact sum_congr rfl fun i _ => (integral_finset_sum _ fun j _ => h i j).symm
    _ ≤ ∫ _ : X, (Fintype.card I : ℝ) ^ 2 ∂μ := by
      refine integral_mono (integrable_finset_sum _ fun i _ => ht i)
        (integrable_const _) fun x => ?_
      simp only [F, pair_sq]
      exact normalized_sum f x
    _ ≤ _ := by
      rw [integral_const, smul_eq_mul]
      exact mul_le_of_le_one_left (sq_nonneg _) hm

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]
  {g : I → Y → ℂ}

theorem common_weights [Nonempty I] (hm : μ.real Set.univ ≤ 1)
    (hn : ν.real Set.univ ≤ 1) (hf : ∀ i, Square μ (f i)) (hg : ∀ i, Square ν (g i)) :
    ∑ i, ∑ j, Real.sqrt (energy μ (pair f i j)) *
                 Real.sqrt (energy ν (pair g i j)) ≤ (Fintype.card I : ℝ) ^ 2 := by
  let a (z : I × I) := energy μ (pair f z.1 z.2)
  let b (z : I × I) := energy ν (pair g z.1 z.2)
  have h := Real.sum_sqrt_mul_sqrt_le (f := a) (g := b) univ
    (fun _ => energy_nonneg _ _) (fun _ => energy_nonneg _ _)
  simp only [Fintype.sum_prod_type, a, b] at h
  refine h.trans ?_
  have hx := Real.sqrt_le_sqrt (energy_sum hm hf)
  have hy := Real.sqrt_le_sqrt (energy_sum hn hg)
  have hab := mul_le_mul hx hy (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [← pow_two, Real.sq_sqrt (sq_nonneg _)] at hab
  exact hab

end CircleLists.Integral
