import CircleLists.Integral.Line

/-! The weighted Bessel estimate for arbitrary subprobabilities. -/
noncomputable section
open MeasureTheory Finset
open scoped ComplexConjugate
namespace CircleLists.Integral

variable {I X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {f : I → X → ℂ} {g : I → Y → ℂ} {P : I → X × Y → ℂ} {m : I → ℕ}

variable [Fintype I] [Nonempty I]

theorem total_bessel
    {V : X × Y → ℂ} {K : X × Y → I → I → ℝ} {a u : ℝ}
    (hm : μ.real Set.univ ≤ 1) (hn : ν.real Set.univ ≤ 1)
    (hP' : ∀ i, Measurable (P i)) (hP : ∀ i z, ‖P i z‖ = 1)
    (he : ∀ i j, m i = m j → P i = P j)
    (hV' : Measurable V) (hV : ∀ z, ‖V z‖ ≤ 1)
    (hk : Mask K) (hmatch : agrees K V) (hdiag : ∀ z i j, m i = m j → K z i j = 1)
    (hpos : ∀ z t, 0 ≤ form (K z) t)
    (ha : 0 ≤ a) (hu : 0 ≤ u)
    (ht : ∀ i j, m i ≠ m j → LineBound μ ν (difference P K i j) u)
    (hf : ∀ i, Square μ (f i)) (hg : ∀ i, Square ν (g i))
    (hh : ∑ i, energy μ (f i) ≤ (Fintype.card I : ℝ))
    (hb : ∀ i, energy ν (g i) ≤ 1) (ho : Orthogonal μ m f)
    (h : a ≤ ∑ i, ∫ z, (test P f g i z * V z).re ∂μ.prod ν) :
    a ^ 2 ≤ 4 * ((Fintype.card I : ℝ) + u * (Fintype.card I : ℝ) ^ 2) := by
  let E := entry (μ.prod ν) (product (density f) (density g)) K (test P f g)
  let D := entry (μ.prod ν) (product (density f) (density g))
    (fun _ => sameCell m) (test P f g)
  let A (i j : I) :=
    Real.sqrt (energy μ (pair f i j)) * Real.sqrt (energy ν (pair g i j))
  have hF (i : I) := Square.test i (hf i) (hg i) (hP' i) (hP i)
  have hdi : Integrable (product (density f) (density g)) (μ.prod ν) :=
    (density_integrable hf).mul_prod (density_integrable hg)
  have lo : a ^ 2 ≤ 4 * ∑ i, ∑ j, E i j :=
    lower_total hF hk hV' hV hmatch hpos (weight_meas hf hg) hdi
      (weight_lower f g) (weight_mass hm hn hf hg hh hb) ha h
  have hupper (i j : I) : E i j ≤ D i j + u * A i j := by
    by_cases hij : m i = m j
    · have hA : 0 ≤ A i j := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have heq : E i j = D i j := by
        simp only [D, E, entry, coeff, sameCell, if_pos hij, hdiag _ i j hij]
      exact heq.le.trans (le_add_of_nonneg_right (mul_nonneg hu hA))
    · have hz : D i j = 0 := by simp [D, entry, coeff, sameCell, hij]
      rw [hz, zero_add]
      exact offdiag hf hg i j (ht i j hij)
  refine lo.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  calc
    _ ≤ ∑ i, ∑ j, (D i j + u * A i j) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => hupper i j
    _ = (∑ i, ∑ j, D i j) + u * ∑ i, ∑ j, A i j := by
      simp only [sum_add_distrib, mul_sum]
    _ ≤ _ := add_le_add (fibre_cap hf hg hP' hP he ho hh hb) (mul_le_mul_of_nonneg_left
      (common_weights hm hn hf hg) hu)
end CircleLists.Integral
