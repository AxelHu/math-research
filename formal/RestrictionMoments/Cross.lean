import RestrictionMoments.Selection

/-!
# The expected bin mass against a deterministic old profile
-/

namespace RestrictionMoments

noncomputable section
open Finset Module
open scoped Classical RealInnerProductSpace

variable {J E : Type*} [Fintype J]

variable [Fintype E] {B : Finset ℝ} {x : E → Space J} {a w : E → ℝ}
    {v d T : ℝ}

theorem mass_nonneg (hw : ∀ i, 0 ≤ w i) (g : E → ℝ) (t : ℝ) :
    0 ≤ mass g w t :=
  sum_nonneg fun i _ => hw i

theorem bin_sum_le (hw : ∀ i, 0 ≤ w i) (g : E → ℝ)
    (s : Finset ℝ) (f : ℝ → ℝ) (hf : ∀ y, 0 ≤ y → 0 ≤ f y) (hz : f 0 = 0) :
    (∑ t ∈ s, f (mass g w t)) ≤ ∑ t ∈ univ.image g, f (mass g w t) := by
  let r := s ∪ univ.image g
  refine (sum_le_sum_of_subset_of_nonneg (show s ⊆ r from subset_union_left)
    (fun t _ _ => hf _ (mass_nonneg hw g t))).trans (le_of_eq ?_)
  symm
  refine sum_subset (show univ.image g ⊆ r from subset_union_right) ?_
  intro t _ ht
  have he : univ.filter (fun i => g i = t) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun i hi => ht ?_
    exact mem_image.mpr ⟨i, mem_univ _, (mem_filter.mp hi).2⟩
  unfold mass
  rw [he, sum_empty, hz]

theorem bin_total_le (hw : ∀ i, 0 ≤ w i) (g : E → ℝ) (s : Finset ℝ) :
    (∑ t ∈ s, mass g w t) ≤ ∑ i, w i := by
  rw [← sum_mass g w]
  exact bin_sum_le hw g s id (fun _ h => h) rfl

theorem bin_peak (hB : 0 < B.card) (hx : ∀ i, x i ≠ 0)
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i ≤ T) (a : E → ℝ) (t : ℝ) :
    (∑ u : J → B, mass (shifted x a (sample u)) w t) ≤
      (Fintype.card (J → B) : ℝ) * (T / B.card) := by
  have hb : 0 < (B.card : ℝ) := by exact_mod_cast hB
  simp only [mass, sum_filter]
  rw [sum_comm]
  calc
    _ ≤ ∑ i, (Fintype.card (J → B) : ℝ) * (w i / B.card) := by
      refine sum_le_sum fun i _ => ?_
      let s := (univ : Finset (J → B)).filter fun u => shifted x a (sample u) i = t
      have hc : s.card * B.card ≤ Fintype.card (J → B) := by
        refine affine_slice hB (hx i) (t-a i) s ?_
        intro u hu
        exact eq_sub_of_add_eq (mem_filter.mp hu).2
      rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_div_assoc, le_div_iff₀ hb,
        mul_right_comm]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (hw i)
    _ ≤ _ := by
      rw [← mul_sum, ← sum_div]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ht hb.le) (by positivity)

theorem mean_cross {p y N M : ℝ} (hp : 0 ≤ p) (hy : 0 ≤ y)
    (hN : 0 ≤ N) (hM : 0 ≤ M) (hd : 0 < d) (hv : 0 < v) (hu : y ≤ N * M) :
    p^v * y ≤ N*d*p^(v+1) + (M/d)^v * y := by
  rcases le_total p (M/d) with h | h
  · exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hp h hv.le) hy).trans
      (le_add_of_nonneg_left (by positivity))
  have he : M ≤ p * d := (div_le_iff₀ hd).mp h
  refine (mul_le_mul_of_nonneg_left
    (hu.trans (mul_le_mul_of_nonneg_left he hN)) (Real.rpow_nonneg hp v)).trans ?_
  rw [Real.rpow_add_of_nonneg hp hv.le zero_le_one, Real.rpow_one]
  exact (le_of_eq (by ring : p^v * (N * (p*d)) = N*d*(p^v*p))).trans
    (le_add_of_nonneg_right (by positivity))

theorem cross_budget (hB : 0 < B.card) (hx : ∀ i, x i ≠ 0)
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i ≤ T)
    (a : E → ℝ) (s : Finset ℝ) (p : ℝ → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hd : 0 < d) (hv : 0 < v) :
    (∑ u : J → B, ∑ t ∈ s, p t ^ v * mass (shifted x a (sample u)) w t) ≤
      (Fintype.card (J → B) : ℝ) *
        (d * (∑ t ∈ s, p t ^ (v+1)) + (T / B.card / d)^v * T) := by
  let N := (Fintype.card (J → B) : ℝ)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hT : 0 ≤ T := (sum_nonneg fun i _ => hw i).trans ht
  have hm : 0 ≤ T / B.card := by positivity
  have hu : (∑ t ∈ s, ∑ u : J → B, mass (shifted x a (sample u)) w t) ≤ N*T := by
    rw [sum_comm]
    refine (sum_le_sum (fun u _ => (bin_total_le hw (shifted x a (sample u)) s).trans ht)).trans ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
  rw [sum_comm]
  simp_rw [← mul_sum]
  apply (sum_le_sum (s := s) (fun t _ => mean_cross (hp t)
    (sum_nonneg fun u _ => mass_nonneg hw (shifted x a (sample u)) t)
    hN hm hd hv (bin_peak hB hx hw ht a t))).trans
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left hu
    (show 0 ≤ (T / B.card / d)^v by positivity))).trans
  unfold N
  exact le_of_eq (by ring)

end
end RestrictionMoments
