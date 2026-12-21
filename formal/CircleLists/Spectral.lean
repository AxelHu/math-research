import CircleLists.Rescale

/-! Bessel's inequality for all the tested singular pairs, including
multiplicities. A separate line test is only needed across fibres. -/
noncomputable section
open Finset
namespace CircleLists

variable {I X Y : Type*} [Fintype I] [Fintype X] [Fintype Y]

/-- The error is linear in the number of pairs. The conclusion has
no singular-value threshold, and there is no input orthogonality. -/
theorem spectral_excess
    {w : X → ℝ} {v : Y → ℝ} {P : I → X × Y → ℂ} {V : X × Y → ℂ}
    {K : X × Y → I → I → ℝ} {m : I → ℕ} {s : I → ℝ} {u : ℝ}
    (hw : ∀ x, 0 ≤ w x) (hm : ∑ x, w x ≤ 1)
    (hv : ∀ y, 0 ≤ v y) (hn : ∑ y, v y ≤ 1)
    (hP : ∀ i z, ‖P i z‖ = 1) (he : ∀ i j, m i = m j → P i = P j)
    (hV : ∀ z, ‖V z‖ ≤ 1)
    (hmatch : agrees K V) (hdiag : ∀ z i j, m i = m j → K z i j = 1)
    (hpos : ∀ z t, 0 ≤ form (K z) t)
    (hs : ∀ i, 0 ≤ s i) (hu : 0 ≤ u)
    (ht : ∀ i j, m i ≠ m j → LineBound w v (difference P K i j) u)
    (f : I → X → ℂ) (g : I → Y → ℂ)
    (hf : ∀ i, energy w (f i) ≤ 1) (hg : ∀ i, energy v (g i) ≤ 1)
    (ho : orthogonalOn w m f)
    (h : ∀ i, s i ≤ ∑ z, product w v z * (test P f g i z * V z).re) :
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
    have hnorm : ∑ i, energy w (scaleFamily c f i) ≤ (Fintype.card I : ℝ) := by
      simp_rw [scale_energy]
      exact le_trans (sum_le_sum fun i _ => mul_le_of_le_one_right (sq_nonneg _) (hf i))
        hsum.1.le
    have htest : a * R ≤ ∑ i, ∑ z, product w v z *
        (test P (scaleFamily c f) g i z * V z).re := by
      simp_rw [scale_test]
      dsimp only [R]
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [pow_two, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (h i) (hc i)
    have ht' := total_bessel hw hm hv hn hP he hV hmatch hdiag hpos (mul_nonneg ha hr.le)
      hu ht (scaleFamily c f) g hnorm hg (scale_orthogonal c ho) htest
    rw [hsum.2] at ht'
    have hc' : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
    change R ≤ _
    apply le_of_mul_le_mul_left _ hc'
    exact ht'.trans_eq (by ring)
  · have hn' : 0 ≤ u * (Fintype.card I : ℝ) := mul_nonneg hu (Nat.cast_nonneg _)
    exact (not_lt.mp hr).trans (by linarith only [hn'])

theorem absorb_excess {s : I → ℝ} {u : ℝ} (h : ∀ i, 8 * u ≤ s i ^ 2)
    (ht : ∑ i, s i ^ 2 ≤ 4 * (1 + u * (Fintype.card I : ℝ))) :
    ∑ i, s i ^ 2 ≤ 8 := by
  have hs := sum_le_sum (s := univ) fun i _ => h i
  simp only [sum_const, card_univ, nsmul_eq_mul] at hs
  linarith only [hs, ht]

end CircleLists
