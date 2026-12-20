import RealMultipliers.PeriodicPeak
import RealMultipliers.Stability

/-! The intrinsic contraction rate and the forcing inequality for matching
cyclic block counts. No assumption on the presence of affine coordinates. -/
noncomputable section
open Filter Set Topology
namespace RealMultipliers
open Blocks

theorem exp_error (z : ℂ) : ‖Complex.exp z - 1‖ ≤ Real.exp (3 * ‖z‖) - 1 := by
  by_cases h : ‖z‖ ≤ 1
  · exact (Complex.norm_exp_sub_one_le h).trans (by
      linarith [Real.add_one_le_exp (3*‖z‖), norm_nonneg z])
  · have h1 := norm_sub_le (Complex.exp z) 1
    rw [norm_one, Complex.norm_exp] at h1
    have h2 := Real.exp_le_exp.mpr (Complex.re_le_norm z)
    have h3 : 3 ≤ Real.exp (2*‖z‖) := by linarith [Real.add_one_le_exp (2*‖z‖)]
    have h4 : 1 ≤ Real.exp ‖z‖ := Real.one_le_exp (norm_nonneg _)
    rw [show 3*‖z‖ = ‖z‖+2*‖z‖ by ring, Real.exp_add]
    linarith [mul_le_mul_of_nonneg_left h3 (Real.exp_pos ‖z‖).le]

variable {ι : Type*} [Finite ι] {Ω : Set ℂ} {φ : ι → ℂ → ℂ}

def Critical (Ω : Set ℂ) (φ : ι → ℂ → ℂ) (α : ℝ) : Prop :=
  0 < α ∧ Tendsto (fun n : ℕ => -(Real.log (multiplierMax Ω φ n) / n)) atTop (𝓝 α)

theorem Family.critical_rate (F : Family Ω φ) :
    ∃ α : ℝ, Critical Ω φ α ∧ DiameterRate Ω φ (Real.exp (-α)) ∧
      DerivativeRate Ω φ (Real.exp (-α)) ∧
      ∀ x ∈ Ω, ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, |logMax φ x n + n*α| ≤ B := by
  obtain ⟨α, hα, hr, he⟩ := F.growth_endpoint
  have hb := fun x hx => (he x hx).1
  refine ⟨α, ⟨hα, F.intrinsic_limit hb⟩, ?_, hr, hb⟩
  exact F.diameter_of_rate (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hα)) hr

/-- The first part of the logarithmic threshold theorem, at the exact exponent.
Equality of the counts at length k alone is sufficient. -/
theorem Family.forcing [DecidableEq ι] (F : Family Ω φ) {α : ℝ} (hα : Critical Ω φ α) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ), 0 < k → ∀ (u v : List ι), u ≠ [] → v ≠ [] →
      u.length = v.length →
      (∀ b : List ι, (cyclic k u).count b = (cyclic k v).count b) →
      ∀ y ∈ Ω, ∀ z ∈ Ω, word φ u y = y → word φ v z = z →
        ‖deriv (word φ u) y / deriv (word φ v) z - 1‖ ≤
          Real.exp (C * (min u.length (k * changes u v) : ℕ) * Real.exp (-α * k)) - 1 := by
  obtain ⟨β, hβ, rate, _⟩ := F.critical_rate
  have he : β = α := tendsto_nhds_unique hβ.2 hα.2
  subst β
  obtain ⟨L, hL, hbound⟩ := F.cyclic_stability (Real.exp_pos _)
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hα.1)) rate
  refine ⟨3*L, by positivity, ?_⟩
  intro k hk u v hu hv hn hc y hy z hz fy fz
  obtain ⟨t, ht, he'⟩ := hbound k hk u v hu hv hn hc y hy z hz fy fz
  rw [← ht]
  apply (exp_error t).trans
  apply sub_le_sub_right _ 1
  apply Real.exp_le_exp.mpr
  rw [mul_comm (-α), Real.exp_nat_mul, mul_assoc 3, mul_assoc 3]
  exact mul_le_mul_of_nonneg_left he' (by norm_num)

end RealMultipliers
