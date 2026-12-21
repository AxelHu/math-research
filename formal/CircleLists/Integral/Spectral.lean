import CircleLists.Integral.Bessel
import CircleLists.Integral.Scale

/-! A spectral excess bound without a lower cutoff on the singular values. -/
noncomputable section
open MeasureTheory Finset
open scoped ComplexConjugate
namespace CircleLists.Integral

variable {I X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {f : I → X → ℂ} {g : I → Y → ℂ} {P : I → X × Y → ℂ} {m : I → ℕ}

variable [Fintype I]

/-- A family may contain arbitrarily many orthogonal left witnesses
for one frequency. The line bound is used only for distinct frequencies. -/
theorem spectral_excess
    {V : X × Y → ℂ} {K : X × Y → I → I → ℝ} {s : I → ℝ} {u : ℝ}
    (hm : μ.real Set.univ ≤ 1) (hn : ν.real Set.univ ≤ 1)
    (hP' : ∀ i, Measurable (P i)) (hP : ∀ i z, ‖P i z‖ = 1)
    (he : ∀ i j, m i = m j → P i = P j)
    (hV' : Measurable V) (hV : ∀ z, ‖V z‖ ≤ 1)
    (hk : Mask K) (hmatch : agrees K V) (hdiag : ∀ z i j, m i = m j → K z i j = 1)
    (hpos : ∀ z t, 0 ≤ form (K z) t)
    (hs : ∀ i, 0 ≤ s i) (hu : 0 ≤ u)
    (ht : ∀ i j, m i ≠ m j → LineBound μ ν (difference P K i j) u)
    (hf : ∀ i, Square μ (f i)) (hg : ∀ i, Square ν (g i))
    (hh : ∀ i, energy μ (f i) ≤ 1) (hb : ∀ i, energy ν (g i) ≤ 1)
    (ho : Orthogonal μ m f)
    (h : ∀ i, s i ≤ ∫ z, (test P f g i z * V z).re ∂μ.prod ν) :
    ∑ i, s i ^ 2 ≤ 4 * (1 + u * (Fintype.card I : ℝ)) := by
  rcases isEmpty_or_nonempty I with hi|hi
  · simp
  let R := ∑ i, s i ^ 2
  by_cases hr : 0 < R
  · let a := Real.sqrt ((Fintype.card I : ℝ) / R)
    let c (i : I) := a * s i
    have ha : 0 ≤ a := Real.sqrt_nonneg _
    have hc (i : I) : 0 ≤ c i := mul_nonneg ha (hs i)
    have hsum : (∑ i, c i ^ 2) = Fintype.card I ∧
        (a * R)^2 = Fintype.card I * R := normalized_coefficients (s := s) hr rfl
    have hnorm : ∑ i, energy μ (scaleFamily c f i) ≤ (Fintype.card I : ℝ) := by
      simp_rw [scale_energy]
      exact le_trans (sum_le_sum fun i _ => mul_le_of_le_one_right (sq_nonneg _) (hh i))
        hsum.1.le
    have htest : a * R ≤ ∑ i, ∫ z,
        (test P (scaleFamily c f) g i z * V z).re ∂μ.prod ν := by
      simp_rw [scale_test]
      dsimp only [R]
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [pow_two, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (h i) (hc i)
    have hcF (i : I) : Square μ (scaleFamily c f i) := (hf i).scale (c i)
    have ht' := total_bessel hm hn hP' hP he hV' hV hk hmatch hdiag hpos
      (mul_nonneg ha hr.le) hu ht hcF hg hnorm hb (scale_orthogonal c ho) htest
    rw [hsum.2] at ht'
    have hc' : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
    change R ≤ _
    apply le_of_mul_le_mul_left _ hc'
    exact ht'.trans_eq (by ring)
  · have hn' : 0 ≤ u * (Fintype.card I : ℝ) := mul_nonneg hu (Nat.cast_nonneg _)
    exact (not_lt.mp hr).trans (by linarith only [hn'])

end CircleLists.Integral
