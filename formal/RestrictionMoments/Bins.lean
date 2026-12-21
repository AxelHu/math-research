import RestrictionMoments.Moment

/-!
# Moments of the actual masses in the occupied bins
-/

namespace RestrictionMoments

noncomputable section
open Finset Module
open scoped Classical RealInnerProductSpace

variable {J E : Type*} [Fintype J]

variable [Fintype E]

def mass (g : E → ℝ) (w : E → ℝ) (t : ℝ) :=
  ∑ e ∈ univ.filter (fun i => g i = t), w e

def powerSum (g : E → ℝ) (w : E → ℝ) (n : ℕ) :=
  ∑ t ∈ univ.image g, mass g w t ^ n

theorem powerSum_succ (g : E → ℝ) (w : E → ℝ) (q : ℕ) :
    powerSum g w (q + 1) = ∑ e, w e * mass g w (g e) ^ q := by
  have hm : ∀ i ∈ (univ : Finset E), g i ∈ univ.image g :=
    fun i hi => mem_image_of_mem g hi
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun t _ => ?_
  rw [pow_succ']
  conv_lhs => lhs; unfold mass
  rw [sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [(mem_filter.mp hi).2]

def index (x : E → Space J) (z : Space J) (e : E) := ⟪x e, z⟫

theorem mass_index (x : E → Space J) (w : E → ℝ) (z : Space J) (e : E) :
    mass (index x z) w (index x z e) = bin x w (x e) z := by
  simp only [mass, sum_filter, bin, index, inner_sub_left, sub_eq_zero]
  exact sum_congr rfl fun _ _ => by split_ifs <;> rfl

variable {x : E → Space J} {w : E → ℝ} {A B : Finset ℝ} {M T : ℝ}

namespace Ensemble

theorem power_bound (p : Ensemble A x w T M) (hB : 0 < B.card) (q : ℕ) :
    (∑ u : J → B, powerSum (index x (sample u)) w (q+1)) ≤
      (Fintype.card (J → B) : ℝ) * (T * charge A B q T M ^ q) := by
  simp_rw [powerSum_succ, mass_index]
  rw [sum_comm]
  simp_rw [← mul_sum]
  calc
    _ ≤ ∑ e, w e * ((Fintype.card (J → B) : ℝ) * charge A B q T M ^ q) :=
      sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (p.centred hB (x e) q) (p.nonneg e)
    _ ≤ T * ((Fintype.card (J → B) : ℝ) * charge A B q T M ^ q) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right p.total
        (mul_nonneg (by positivity) (pow_nonneg (p.charge_nonneg B q) q))
    _ = _ := by ring

theorem small_weights (p : Ensemble A x w T M) (hB : 0 < B.card)
    (hp : M * B.card ≤ T) (q : ℕ) :
    (∑ u : J → B, powerSum (index x (sample u)) w (q+1)) ≤
      (Fintype.card (J → B) : ℝ) *
        (((A.card : ℝ)^q + 1)^q * T^(q+1) / (B.card : ℝ)^q) := by
  have hb : 0 < (B.card : ℝ) := by exact_mod_cast hB
  have hu : charge A B q T M ≤ ((A.card : ℝ)^q + 1) * (T / B.card) := by
    rw [charge, add_mul, one_mul]
    exact add_le_add_left (mul_le_mul_of_nonneg_left ((le_div_iff₀ hb).mpr hp)
      (by positivity)) _
  apply (p.power_bound hB q).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (p.charge_nonneg B q) hu q) p.total_nonneg).trans
  rw [mul_pow, div_pow, pow_succ]
  exact le_of_eq (by ring)

end Ensemble

end
end RestrictionMoments
