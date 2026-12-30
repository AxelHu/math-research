module
public import CommutingLifts.EndpointFusionPolar

/-!
# Uniqueness of the leading contributions at the current degree
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace EndpointFusion

open Finset
open scoped Classical

namespace Polar

variable {ι : Type*}

theorem margin (I : Finset ι) (a b : ι → ℕ)
    (h : ∀ i ∈ I, a i ≤ b i) (i : ι) (hi : i ∈ I) :
    b i + (∑ j ∈ I, a j) ≤ a i + (∑ j ∈ I, b j) := by
  classical
  have he := sum_le_sum (s := I.erase i)
    (fun j hj => h j (mem_of_mem_erase hj))
  rw [← add_sum_erase I a hi, ← add_sum_erase I b hi]
  omega

/-- a,b are the w- and z-degrees in the terminal volumes, e,f
those in all residual slots. t,g refer to the distinguished term.
Its rank one is expressed by t ≤ 1. -/
theorem forced (I : Finset ι) (a b : ι → ℕ) (r d u e f t g : ℕ)
    (hd : 1 ≤ d) (hr : u+d < r)
    (h : ∀ i ∈ I, Volume r (a i) (b i))
    (he : f ≤ (d-1)*e) (ht : t ≤ 1) (hg : g ≤ (u+d)*t)
    (hw : (∑ i ∈ I, a i)+e+t = I.card+1)
    (hz : (r-1)*I.card+u+d ≤ (∑ i ∈ I, b i)+f+g) :
    e = 0 ∧ f = 0 ∧ t = 1 ∧ g = u+d ∧
      ∀ i ∈ I, a i = 1 ∧ b i = r-1 := by
  have hr' : 1 ≤ r := by omega
  have hv : ∀ i ∈ I, b i ≤ (r-1)*a i :=
    fun i hi => (volume_loss hr' (h i hi)).1
  have hs := sum_le_sum (s := I) hv
  rw [← mul_sum] at hs
  have h₀ := congrArg (fun j => (r-1)*j) hw
  rw [mul_add, mul_add, mul_add, mul_one] at h₀
  have h₁ := outside hr he hd
  have ht' : g ≤ (r-1)*t := le_trans hg (Nat.mul_le_mul_right _ (by omega))
  have he' : e = 0 := by omega
  subst e
  simp only [mul_zero] at he h₀
  have ha : ∀ i ∈ I, a i ≤ 1 := by
    intro i hi
    have hm := margin I b _ hv i hi
    rw [← mul_sum] at hm
    have h₂ := (volume_loss hr' (h i hi)).2
    omega
  have hle := sum_le_sum (s := I) ha
  rw [sum_const, smul_eq_mul, mul_one] at hle
  have ht'' : t = 1 := by omega
  subst t
  simp only [mul_one] at hg h₀
  refine ⟨rfl, by omega, rfl, by omega, ?_⟩
  intro i hi
  have ha' := margin I a _ ha i hi
  rw [sum_const, smul_eq_mul, mul_one] at ha'
  have ha₁ : a i = 1 := by have := ha i hi; omega
  have hm := margin I b _ hv i hi
  have hbi := hv i hi
  rw [← mul_sum, ha₁, mul_one] at hm
  rw [ha₁, mul_one] at hbi
  exact ⟨ha₁, by omega⟩

end Polar

end EndpointFusion

end
end CommutingLifts
