import RestrictionMoments.Fractional
import RestrictionMoments.Translated
import RestrictionMoments.Increment

/-!
# Translated bins with arbitrary positive real exponents
-/

namespace RestrictionMoments

noncomputable section
open Finset Module
open scoped Classical RealInnerProductSpace

variable {J E : Type*} [Fintype J]

variable [Fintype E] {x : E → Space J} {a w : E → ℝ} {B : Finset ℝ}
    {v : ℝ}

theorem mass_ge (hw : ∀ e, 0 ≤ w e) (g : E → ℝ) (e : E) :
    w e ≤ mass g w (g e) :=
  single_le_sum (f := w) (fun i _ => hw i) (mem_filter.mpr ⟨mem_univ _, rfl⟩)

theorem mass_le (hw : ∀ e, 0 ≤ w e) (g : E → ℝ) (t : ℝ) :
    mass g w t ≤ ∑ e, w e :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun e _ _ => hw e)

theorem realPowerSum_succ (hw : ∀ e, 0 ≤ w e) (g : E → ℝ) (hv : 0 < v) :
    realPowerSum g w (v+1) = ∑ e, w e * mass g w (g e) ^ v := by
  have hm : ∀ i ∈ (univ : Finset E), g i ∈ univ.image g :=
    fun i hi => mem_image_of_mem g hi
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun t _ => ?_
  have ht : 0 ≤ mass g w t := sum_nonneg fun e _ => hw e
  rw [Real.rpow_add_of_nonneg ht hv.le zero_le_one, Real.rpow_one, mul_comm]
  conv_lhs => lhs; unfold mass
  rw [sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [(mem_filter.mp hi).2]

def cost (T H v : ℝ) :=
  if v ≤ 1 then (T/H)^v else v*T^(v-1)*(T/H)

theorem low_degree (hB : 0 < B.card)
    (hi : ∀ i j, x i = x j → a i = a j → i = j)
    (hw : ∀ e, 0 ≤ w e) (hv : 0 < v) :
    (∑ u : J → B, realPowerSum (shifted x a (sample u)) w (v+1)) ≤
      (Fintype.card (J → B) : ℝ) *
        ((∑ e, w e ^ (v+1)) + (∑ e, w e) * cost (∑ e, w e) B.card v) := by
  let N := (Fintype.card (J → B) : ℝ)
  let T := ∑ e, w e
  have ht : 0 ≤ T := sum_nonneg fun i _ => hw i
  have hmean (e : E) :
      (∑ u : J → B, mass (shifted x a (sample u)) w (shifted x a (sample u) e) ^ v) ≤
        N * ((w e)^v + cost T B.card v) :=
    mean_rpow _ (hw e) (div_nonneg ht (Nat.cast_nonneg _))
      (fun _ => mass_ge hw _ e) (fun _ => mass_le hw _ _) (mean_mass hB hi hw e) hv
  simp_rw [realPowerSum_succ hw _ hv]
  rw [sum_comm]
  simp_rw [← mul_sum]
  refine (sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (hmean e) (hw e))).trans ?_
  have hh (e : E) :
      w e * (N * (w e ^ v + cost T B.card v)) =
        N * (w e ^ (v+1) + w e * cost T B.card v) := by
    rw [Real.rpow_add_of_nonneg (hw e) hv.le zero_le_one, Real.rpow_one]
    ring
  simp_rw [hh]
  rw [← mul_sum, sum_add_distrib, ← sum_mul]

end
end RestrictionMoments
