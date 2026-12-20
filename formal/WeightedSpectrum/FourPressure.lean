import WeightedSpectrum.FourProduct
import Mathlib.Analysis.MeanInequalitiesPow

/-! Submultiplicativity of the tilted partition sum on distinct maps.
At each product the reference probability is merged before raising it
to the tilted exponent. -/

noncomputable section
namespace WeightedSpectrum.Four
open Finset
open scoped Classical

namespace Dual

private theorem rpow_sum {ι : Type*} {A : Finset ι} {p : ι → ℝ} {α : ℝ}
    (hp : ∀ i ∈ A, 0 ≤ p i) (hα : 0 < α) (hα' : α ≤ 1) :
    (∑ i ∈ A, p i)^α ≤ ∑ i ∈ A, (p i)^α := by
  induction A using Finset.induction_on with
  | empty => simp [Real.zero_rpow hα.ne']
  | @insert x A hx ih =>
    rw [sum_insert hx, sum_insert hx]
    have h := fun i hi => hp i (mem_insert_of_mem hi)
    exact (Real.rpow_add_le_add_rpow (hp x (mem_insert_self _ _))
      (sum_nonneg h) hα.le hα').trans (add_le_add_right (ih h) _)

theorem power_form {p : Label → ℝ} {g : Label} (hp : 0 < p g) (hg : 0 < g.1)
    (s x : ℝ) :
    weight p s x g = (p g)^((1/16)/(x+1/16)) * g.1^((s+x-1)/(x+1/16)) := by
  rw [weight, Real.rpow_def_of_pos hp, Real.rpow_def_of_pos hg, ← Real.exp_add]
  congr 1
  ring

end Dual

namespace System
variable (S : System) (p : Law)

theorem output_pos {n : ℕ} {g : Label} (hg : g ∈ S.products n) : 0 < g.1 := by
  obtain ⟨w,_,rfl⟩ := mem_image.mp hg
  exact weight_pos S.factor_pos w

private theorem one_fibre (s : ℝ) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    {n m : ℕ} {g : Label} (hg : g ∈ S.products (n+m)) :
    Dual.weight (S.reference p (n+m)) s x g ≤
      ∑ z ∈ S.products n ×ˢ S.products m with combine z = g,
        Dual.weight (S.reference p n) s x z.1 * Dual.weight (S.reference p m) s x z.2 := by
  let a := (1/16)/(x+1/16)
  have hp : 0 < x+1/16 := by linarith [hx.1]
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1 := (div_le_one hp).mpr (by linarith [hx.1])
  rw [Dual.power_form (S.reference_pos p hg) (S.output_pos hg), S.reference_split p hg]
  have hb : 0 ≤ g.1^((s+x-1)/(x+1/16)) := Real.rpow_nonneg (S.output_pos hg).le _
  refine (mul_le_mul_of_nonneg_right (Dual.rpow_sum ?_ ha ha') hb).trans_eq ?_
  · exact fun z _ => mul_nonneg (S.reference_nonneg p n z.1) (S.reference_nonneg p m z.2)
  rw [sum_mul]
  refine sum_congr rfl (fun z hz => ?_)
  obtain ⟨ht,he⟩ := mem_filter.mp hz
  obtain ⟨h₁,h₂⟩ := mem_product.mp ht
  have p₁ := S.reference_pos p h₁
  have p₂ := S.reference_pos p h₂
  have r₁ := S.output_pos h₁
  have r₂ := S.output_pos h₂
  rw [Dual.power_form p₁ r₁, Dual.power_form p₂ r₂, ← he,
    Real.mul_rpow p₁.le p₂.le,
    show (combine z).1 = z.1.1*z.2.1 from rfl, Real.mul_rpow r₁.le r₂.le]
  exact mul_mul_mul_comm _ _ _ _

theorem testSum_product (s : ℝ) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (n m : ℕ) :
    S.testSum p (n+m) s x ≤ S.testSum p n s x * S.testSum p m s x := by
  unfold testSum Dual.partition
  refine (sum_le_sum (fun g hg => S.one_fibre p s hx hg)).trans_eq ?_
  have hm : ∀ z ∈ S.products n ×ˢ S.products m, combine z ∈ S.products (n+m) :=
    fun _ hz => S.combine_mem hz
  rw [sum_fiberwise_of_maps_to hm, sum_product]
  simp only [← mul_sum, ← sum_mul]

end System
end WeightedSpectrum.Four
