import CircleLists.Integral.Lower

/-! The unweighted same-frequency integral is exactly diagonal. -/
noncomputable section
open MeasureTheory Finset
open scoped ComplexConjugate
namespace CircleLists.Integral

variable {I X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {f : I → X → ℂ} {g : I → Y → ℂ} {P : I → X × Y → ℂ} {m : I → ℕ}

def Orthogonal (μ : Measure X) (m : I → ℕ) (f : I → X → ℂ) : Prop :=
  ∀ i j, m i = m j → i ≠ j → (∫ x, f i x * conj (f j x) ∂μ) = 0

theorem fibre_orthogonal
    (hf : ∀ i, Square μ (f i)) (hg : ∀ i, Square ν (g i))
    (hP : ∀ i z, ‖P i z‖ = 1) (he : ∀ i j, m i = m j → P i = P j)
    (ho : Orthogonal μ m f) {i j : I} (hij : i ≠ j) :
    entry (μ.prod ν) (fun _ => 1) (fun _ => sameCell m) (test P f g) i j = 0 := by
  by_cases h : m i = m j
  · have hterm (z : X × Y) :
        test P f g i z * conj (test P f g j z) =
        (f i z.1 * conj (f j z.1)) * (g i z.2 * conj (g j z.2)) := by
      have hp : P j z * conj (P j z) = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hP j, one_pow, Complex.ofReal_one]
      simp only [test, map_mul, he i j h]
      calc
        _ = P j z * conj (P j z) * ((f i z.1 * conj (f j z.1)) *
              (g i z.2 * conj (g j z.2))) := by ring
        _ = _ := by rw [hp, one_mul]
    simp only [entry, coeff, sameCell, if_pos h, one_div, inv_one, one_mul, hterm]
    have hp := integral_re (((hf i).cross (hf j)).mul_prod ((hg i).cross (hg j)))
    rw [integral_prod_mul (fun x => f i x * conj (f j x))
      (fun y => g i y * conj (g j y))] at hp
    erw [ho i j h hij, zero_mul, map_zero] at hp
    exact hp
  · simp [entry, coeff, sameCell, h]

theorem fibre_raw [Fintype I]
    (hf : ∀ i, Square μ (f i)) (hg : ∀ i, Square ν (g i))
    (hP : ∀ i z, ‖P i z‖ = 1) (he : ∀ i j, m i = m j → P i = P j)
    (ho : Orthogonal μ m f) :
    (∑ i, ∑ j, entry (μ.prod ν) (fun _ => 1) (fun _ => sameCell m) (test P f g) i j) =
    ∑ i, energy μ (f i) * energy ν (g i) := by
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · simp only [entry, coeff, sameCell, if_true, div_one, one_mul, Complex.mul_conj,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq, test, norm_mul, hP, mul_pow]
    exact integral_prod_mul (fun x => ‖f i x‖ ^ 2) (fun y => ‖g i y‖ ^ 2)
  · exact fun j _ hij => fibre_orthogonal hf hg hP he ho hij.symm

variable [Fintype I]

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
theorem weight_meas (hf : ∀ i, Square μ (f i)) (hg : ∀ i, Square ν (g i)) :
    Measurable (product (density f) (density g)) :=
  ((density_meas hf).comp measurable_fst).mul ((density_meas hg).comp measurable_snd)

omit [MeasurableSpace X] [MeasurableSpace Y] in
theorem weight_lower (f : I → X → ℂ) (g : I → Y → ℂ) (z : X × Y) :
    1 ≤ product (density f) (density g) z :=
  one_le_mul_of_one_le_of_one_le (one_le_density _ _) (one_le_density _ _)

theorem fibre_cap
    (hf : ∀ i, Square μ (f i)) (hg : ∀ i, Square ν (g i))
    (hP' : ∀ i, Measurable (P i)) (hP : ∀ i z, ‖P i z‖ = 1)
    (he : ∀ i j, m i = m j → P i = P j) (ho : Orthogonal μ m f)
    (hh : ∑ i, energy μ (f i) ≤ (Fintype.card I : ℝ))
    (hb : ∀ i, energy ν (g i) ≤ 1) :
    ∑ i, ∑ j, entry (μ.prod ν) (product (density f) (density g))
      (fun _ => sameCell m) (test P f g) i j ≤ (Fintype.card I : ℝ) := by
  have hF (i : I) := Square.test i (hf i) (hg i) (hP' i) (hP i)
  have h := cell_drop m hF (weight_meas hf hg) (weight_lower f g)
  rw [fibre_raw hf hg hP he ho] at h
  exact h.trans ((sum_le_sum fun i _ =>
    mul_le_of_le_one_right (energy_nonneg _ _) (hb i)).trans hh)

end CircleLists.Integral
