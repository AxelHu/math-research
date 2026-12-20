import RareLevels.Mean

/-! Charging a positive ratio once across all regions. The exponent
cancellation keeps the bound independent of the ratio. -/

noncomputable section
namespace RareLevels
open MeasureTheory Finset

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {I J : Type*} [Fintype I] [Fintype J]
variable {p q A : ℝ} {x y : Ω → ℝ}

def countPos (s : I → ℝ) := (univ.filter fun i => 0 < s i).card

theorem charge_one (hpq : p.HolderConjugate q) (ha : 0 ≤ A)
    (hx : Integrable x μ) (hy : Integrable y μ)
    {s t : ℝ} (hs : 0 ≤ s)
    (hb : 0 < s → (∫ ω, hinge s (x ω) (y ω) ∂μ) ≤ t * s^(1-p)) :
    Below μ (fun ω => cap p q A s * hinge s (x ω) (y ω))
      (if 0 < s then A * (q^(p-1) * t) else 0) := by
  rcases hs.eq_or_lt with h|h
  · subst s
    simp only [cap_zero hpq,zero_mul,lt_self_iff_false,if_false]
    exact ⟨integrable_zero _ _ _,by simp⟩
  rw [if_pos h,← cap_charge hpq h]
  have h₁ := (Below.exact (hinge_integrable hx hy s)).relax (hb h)
  exact h₁.scale (mul_nonneg ha (Real.rpow_nonneg (mul_nonneg hpq.symm.pos.le hs) _))

theorem charge_all (hpq : p.HolderConjugate q) (ha : 0 ≤ A)
    (hx : Integrable x μ) {Y : J → Ω → ℝ} (hy : ∀ j, Integrable (Y j) μ)
    {s : J → I → ℝ} (hs : ∀ j i, 0 ≤ s j i)
    {t : J → ℝ}
    (hb : ∀ j i, 0 < s j i →
      (∫ ω, hinge (s j i) (x ω) (Y j ω) ∂μ) ≤ t j * s j i ^ (1-p)) :
    Below μ (fun ω => allowance p q A s (x ω) (fun j => Y j ω))
      (A * (q^(p-1) * ∑ j, countPos (s j) * t j)) := by
  have h₁ := Below.all (fun j => Below.all
    (fun i => charge_one hpq ha hx (hy j) (hs j i) (hb j i)))
  refine h₁.relax ?_
  rw [Finset.mul_sum,Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,countPos]
  exact le_of_eq (by ring)

end RareLevels
