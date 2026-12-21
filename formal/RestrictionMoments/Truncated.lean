import RestrictionMoments.Anchor
import RestrictionMoments.Below
import RestrictionMoments.Excess

/-!
# A real exponent bound at a truncated anchor
-/

namespace RestrictionMoments

noncomputable section
open Finset Module
open scoped Classical RealInnerProductSpace

variable {J E : Type*} [Fintype J]

theorem sum_moment {I : Type*} [Fintype I] {t v : ℝ} {q : ℕ}
    (ht : 0 < t) (hv : 0 < v) (hq : v ≤ (q : ℝ))
    (z : I → ℝ) (hz : ∀ i, 0 ≤ z i)
    (hu : (∑ i, z i ^ q) ≤ (Fintype.card I : ℝ) * t^q) :
    (∑ i, z i ^ v) ≤ (Fintype.card I : ℝ) * (2 * t^v) := by
  have he (i : I) : (z i / t)^v ≤ 1 + (z i / t)^q := by
    have h₁ := div_nonneg (hz i) ht.le
    rcases le_total (z i / t) 1 with h | h
    · exact (Real.rpow_le_one h₁ h hv.le).trans (le_add_of_nonneg_right (pow_nonneg h₁ q))
    · have h' := Real.rpow_le_rpow_of_exponent_le h hq
      rw [Real.rpow_natCast] at h'
      exact h'.trans (le_add_of_nonneg_left zero_le_one)
  have hh := sum_le_sum (s := univ) fun i _ => he i
  simp_rw [Real.div_rpow (hz _) ht.le, div_pow] at hh
  rw [← sum_div, sum_add_distrib, ← sum_div, sum_const, card_univ, nsmul_eq_mul, mul_one] at hh
  have hr := (div_le_iff₀ (pow_pos ht q)).mpr hu
  rw [← mul_assoc]
  apply (div_le_iff₀ (Real.rpow_pos_of_pos ht v)).mp
  linarith

theorem two_term {s t A v : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hA : 0 ≤ A) (hv : 0 < v) :
    (A*s + t)^v ≤ (A+1)^v * (s^v + t^v) := by
  have h : A*s + t ≤ (A+1) * max s t := by
    rw [add_mul, one_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hA) (le_max_right _ _)
  have h' : (max s t)^v ≤ s^v + t^v := by
    rcases le_total s t with hh | hh
    · rw [max_eq_right hh]
      exact le_add_of_nonneg_left (Real.rpow_nonneg hs v)
    · rw [max_eq_left hh]
      exact le_add_of_nonneg_right (Real.rpow_nonneg ht v)
  apply (Real.rpow_le_rpow (by positivity) h hv.le).trans
  rw [Real.mul_rpow (by positivity) (le_max_of_le_left hs)]
  exact mul_le_mul_of_nonneg_left h' (by positivity)

variable [Fintype E] {x : E → Space J} {a w : E → ℝ} {A B : Finset ℝ}
  {v T M : ℝ} {q : ℕ}

namespace Table

omit [Fintype J] in
theorem truncate (p : Table A x a w T M) (e : E) :
    Table A x a (below w e) T (w e) where
  positive := p.positive
  injective := p.injective
  entries := p.entries
  nonneg := below_nonneg p.nonneg e
  peak := by
    intro i
    unfold below
    split
    · assumption
    · exact p.nonneg _
  peak_nonneg := p.nonneg e
  total := by
    apply le_trans _ p.total
    refine sum_le_sum fun i _ => ?_
    unfold below
    split
    · exact le_rfl
    · exact p.nonneg _
  total_nonneg := p.total_nonneg

theorem truncated_moment (p : Table A x a w T M) (hB : 0 < B.card)
    (hT : 0 < T) (e : E) (hv : 0 < v) (hq : v ≤ (q : ℝ)) :
    (∑ u : J → B, mass (shifted x a (sample u)) (below w e)
        (shifted x a (sample u) e) ^ v) ≤
      (Fintype.card (J → B) : ℝ) * (2 * ((A.card : ℝ)^q + 1)^v) *
          (w e ^ v + (T / B.card)^v) := by
  have hb : 0 < (B.card : ℝ) := by exact_mod_cast hB
  have ht : 0 < Ensemble.charge A B q T (w e) :=
    add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) (p.nonneg e)) (div_pos hT hb)
  have hh := sum_moment ht hv hq
    (fun u : J → B => mass (shifted x a (sample u)) (below w e)
      (shifted x a (sample u) e))
    (fun _ => sum_nonneg fun j _ => below_nonneg p.nonneg e j)
    ((p.truncate e).anchored hB e q)
  apply hh.trans
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (two_term (p.nonneg e) (div_pos hT hb).le (by positivity) hv)
    (by norm_num)) (Nat.cast_nonneg _)

end Table

end
end RestrictionMoments
