import RestrictionMoments.Bins

/-!
# Translated coefficient sizes and the same-frequency excess
-/

namespace RestrictionMoments

noncomputable section
open Finset Module
open scoped Classical RealInnerProductSpace

variable {J E : Type*} [Fintype J]

variable {B : Finset ℝ}

theorem affine_slice (hB : 0 < B.card) {v : Space J} (hv : v ≠ 0) (c : ℝ)
    (s : Finset (J → B)) (h : ∀ u ∈ s, ⟪v, sample u⟫ = c) :
    s.card * B.card ≤ Fintype.card (J → B) := by
  let U := Submodule.span ℝ {v}
  have he : finrank ℝ Uᗮ + 1 = Fintype.card J := by
    have hr := U.finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace] at hr
    have h₁ : finrank ℝ U = 1 := finrank_span_singleton hv
    omega
  have hd : ∀ a ∈ s, ∀ b ∈ s, sample a - sample b ∈ Uᗮ := by
    intro a ha b hb
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_comm,
      inner_sub_right, h a ha, h b hb, sub_self]
  apply (Nat.mul_le_mul_right B.card (sample_grid hB s Uᗮ hd)).trans
  rw [← pow_succ, he, Fintype.card_fun, Fintype.card_coe]

def shifted (x : E → Space J) (a : E → ℝ) (z : Space J) (e : E) :=
  index x z e + a e

variable {x : E → Space J} {a w : E → ℝ} {e f : E}

/-- Distinct intercepts allow the same type to use every occupied old bin. -/
theorem pair_count (hB : 0 < B.card)
    (hi : ∀ i j, x i = x j → a i = a j → i = j) (hne : e ≠ f) :
    ((univ : Finset (J → B)).filter fun u =>
       shifted x a (sample u) e = shifted x a (sample u) f).card * B.card ≤
         Fintype.card (J → B) := by
  by_cases h : x e = x f
  · have h' : a e ≠ a f := fun ha => hne (hi e f h ha)
    simp [shifted, index, h, h']
  · refine affine_slice hB (sub_ne_zero.mpr h) (a f - a e) _ ?_
    intro u hu
    have h' := (mem_filter.mp hu).2
    simp only [shifted, index] at h'
    rw [inner_sub_left]
    linarith

theorem pair_weight (hB : 0 < B.card)
    (hi : ∀ i j, x i = x j → a i = a j → i = j)
    (hw : ∀ i, 0 ≤ w i) (e f : E) :
    (∑ u : J → B, if shifted x a (sample u) f = shifted x a (sample u) e
       then w f else 0) ≤
      (Fintype.card (J → B) : ℝ) * ((if f = e then w e else 0) + w f / B.card) := by
  have hb : 0 < (B.card : ℝ) := by exact_mod_cast hB
  by_cases h : f = e
  · subst f
    simp only [if_true, sum_const, card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (div_nonneg (hw e) hb.le))
      (by positivity)
  · rw [if_neg h, zero_add, ← sum_filter, sum_const, nsmul_eq_mul]
    have hc := pair_count hB hi h
    rw [← mul_div_assoc, le_div_iff₀ hb, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (hw f)

variable [Fintype E]

theorem mean_mass (hB : 0 < B.card)
    (hi : ∀ i j, x i = x j → a i = a j → i = j)
    (hw : ∀ i, 0 ≤ w i) (e : E) :
    (∑ u : J → B, mass (shifted x a (sample u)) w (shifted x a (sample u) e)) ≤
      (Fintype.card (J → B) : ℝ) * (w e + (∑ i, w i) / B.card) := by
  simp only [mass, sum_filter]
  rw [sum_comm]
  apply (sum_le_sum (fun f _ => pair_weight hB hi hw e f)).trans
  rw [← mul_sum, sum_add_distrib, ← sum_div]
  simp

theorem translated_energy (hB : 0 < B.card)
    (hi : ∀ i j, x i = x j → a i = a j → i = j)
    (hw : ∀ i, 0 ≤ w i) :
    (∑ u : J → B, powerSum (shifted x a (sample u)) w 2) ≤
      (Fintype.card (J → B) : ℝ) * ((∑ i, (w i)^2) + (∑ i, w i)^2 / B.card) := by
  simp_rw [powerSum_succ _ _ 1, pow_one]
  rw [sum_comm]
  simp_rw [← mul_sum]
  refine (sum_le_sum (fun e _ =>
    mul_le_mul_of_nonneg_left (mean_mass hB hi hw e) (hw e))).trans ?_
  simp_rw [← mul_assoc, mul_add, mul_comm (w _) (Fintype.card (J → B) : ℝ), mul_assoc]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_mul]
  simp_rw [← sq]
  exact le_of_eq (by ring)

end
end RestrictionMoments
