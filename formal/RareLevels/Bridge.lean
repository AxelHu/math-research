import RareLevels.Raw
import TwoIndicators.Paths

/-! The two regional norms give the profile from preprint 202.
An actual binary table with both assignments tight thus pays the
whole directional correction. -/

noncomputable section
namespace RareLevels.Two
open Finset TwoIndicators

variable {p q δ w v τ : ℝ}

theorem norm_scale {J : Type*} [Fintype J] (p : ℝ)
    {c : ℝ} (hc : 0 < c) {y : J → ℝ} (hy : ∀ j, 0 ≤ y j) (hp : 0 < p) :
    norm p (fun j => c*y j) = c * norm p y := by
  have h : 0 ≤ ∑ j, (y j)^p := sum_nonneg fun j _ => Real.rpow_nonneg (hy j) _
  have he (j : J) : (c*y j)^p = c^p * (y j)^p := Real.mul_rpow hc.le (hy j)
  simp only [norm,he,← mul_sum]
  rw [Real.mul_rpow (Real.rpow_nonneg hc.le _) h,one_div,Real.rpow_rpow_inv hc.le hp.ne']

theorem region_profile (p q w v τ : ℝ) :
    ∑ c, norm p (direction p q w v τ c) =
      profile p (w^(1/p)) (v^(1/p)) (τ^(1/q)) ((1-τ)^(1/q)) := by
  simp only [Fintype.sum_bool,norm,direction,mean,profile,gauge,
    Bool.false_eq_true,if_false,if_true,Bool.not_true,Bool.not_false,one_div]

theorem region_scale (hpq : p.HolderConjugate q) (hδ : 0 < δ)
    (hw : 0 < w) (hv : 0 < v) (ht : τ ∈ Set.Icc (0:ℝ) 1) :
    (∑ c, norm p (direction p q (δ*w) (δ*v) τ c))^p =
      δ * (∑ c, norm p (direction p q w v τ c))^p := by
  have h₀ := direction_nonneg hpq hw hv ht
  have h₁ : 0 ≤ ∑ c, norm p (direction p q w v τ c) :=
    sum_nonneg fun c _ => norm_nonneg p (h₀ c)
  have h₂ (c : Bool) :
      direction p q (δ*w) (δ*v) τ c = fun j => δ^(1/p)*direction p q w v τ c j := by
    funext j
    cases j <;> simp [direction,mean,Real.mul_rpow hδ.le hw.le,Real.mul_rpow hδ.le hv.le,
      mul_assoc]
  have h₃ (c : Bool) :
      norm p (direction p q (δ*w) (δ*v) τ c) = δ^(1/p) * norm p (direction p q w v τ c) := by
    rw [h₂ c,norm_scale p (Real.rpow_pos_of_pos hδ _) (h₀ c) hpq.pos]
  simp_rw [h₃]
  rw [← Finset.mul_sum,Real.mul_rpow (Real.rpow_nonneg hδ.le _) h₁,one_div,
    Real.rpow_inv_rpow hδ.le hpq.pos.ne']

theorem region_binary (hpq : p.HolderConjugate q) (hδ : 0 < δ)
    (hw : 0 < w) (hv : 0 < v) (hwv : w+v=1) (ht : τ ∈ Set.Ioo (0:ℝ) 1) :
    ∃ A B U V : ℝ, Feasible q A B U V ∧
      (A+U)^q+B^q=1 ∧ A^q+(B+V)^q=1 ∧
      (∑ c, norm p (direction p q (δ*w) (δ*v) τ c))^p ≤
        δ * (mixture p (w^(1/p)) (v^(1/p)) A B U V)^p := by
  have hw' := weights_arc hpq.pos hw hv hwv
  have ht' := weights_arc hpq.symm.pos ht.1 (sub_pos.mpr ht.2) (by ring)
  obtain ⟨A,B,U,V,h,h₁,h₂,h₃⟩ := profile_le_mixture hpq hw' ht'
  refine ⟨A,B,U,V,h,h₁,h₂,?_⟩
  have ht₀ := Set.Ioo_subset_Icc_self ht
  rw [region_scale hpq hδ hw hv ht₀]
  apply mul_le_mul_of_nonneg_left _ hδ.le
  have h₄ := direction_nonneg hpq hw hv ht₀
  apply Real.rpow_le_rpow (sum_nonneg fun c _ => norm_nonneg p (h₄ c)) _ hpq.pos.le
  rw [region_profile,one_div,one_div]
  exact h₃

end RareLevels.Two
