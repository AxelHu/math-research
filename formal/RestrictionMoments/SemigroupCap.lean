import RestrictionMoments.CriticalCap
import RestrictionMoments.Simplex

/-!
# Optimal upper restriction constants on the actual semigroup

The only remaining arithmetic input is the quantitative dictionary of
minimal ratios, supplied by the unit equation theorem in Section 2.
-/

namespace RestrictionMoments

noncomputable section
open Finset MeasureTheory SemigroupLimits Real Filter
open scoped Topology

variable {J : Type*} {p : J → ℕ} {u : Finset J}

def semigroupConstant (p : J → ℕ) (u : Finset J) : ℝ :=
  (simplexWeight (fun i => log (p i)) u)⁻¹

theorem semigroupConstant_pos (hp : ∀ j ∈ u, 1 < p j) :
    0 < semigroupConstant p u := by
  refine inv_pos.mpr (mul_pos (by exact_mod_cast Nat.factorial_pos _) ?_)
  exact prod_pos fun j hj => log_pos (by exact_mod_cast hp j hj)

theorem semigroup_growth (hp : ∀ j ∈ u, 1 < p j) :
    CountBound (generated p u) u.card (semigroupConstant p u) := by
  intro η hη
  let U := ∑ j ∈ u, log (p j)
  let C := semigroupConstant p u
  have hc : 0 < C := semigroupConstant_pos hp
  have ht : Tendsto (fun k : ℕ => U / log k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hv : Tendsto (fun k : ℕ => C * (1+U/log k)^u.card) atTop (𝓝 C) := by
    simpa only [add_zero, one_pow, mul_one] using
      (tendsto_const_nhds (x := C)).mul
        (((tendsto_const_nhds (x := (1 : ℝ))).add ht).pow u.card)
  filter_upwards [eventually_gt_atTop 1,
    hv.eventually (gt_mem_nhds (show C < C+η by linarith))] with k hk ht' s hs h
  have h₁ := generated_count hp hk.le hs h
  have hl : 0 < log k := log_pos (by exact_mod_cast hk)
  have h₂ : (s.card : ℝ) ≤ C * (log k + U)^u.card := by
    suffices (s.card : ℝ) ≤ (log k + U)^u.card * C from by rwa [mul_comm] at this
    have hn : 0 < simplexWeight (fun i => log (p i)) u := inv_pos.mp hc
    unfold C semigroupConstant
    rw [← div_eq_mul_inv, le_div_iff₀ hn]
    exact h₁
  calc
    (s.card : ℝ) ≤ C * (log k + U)^u.card := h₂
    _ = C * (1 + U/log k)^u.card * (log k)^u.card := by
      rw [mul_assoc, ← mul_pow, add_mul, one_mul, div_mul_cancel₀ _ hl.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right ht'.le (by positivity)

theorem semigroup_restriction {I : Type*} (μ : I → Measure Point) [∀ i, IsProbabilityMeasure (μ i)]
    {K ρ ε A : ℝ} {D : ℕ}
    (hr : 0 < ρ) (hK : 1 ≤ K) (hμ : ∀ i, Lorentz (μ i) ρ K)
    (hp : ∀ j ∈ u, 1 < p j) (hD : Dictionaries (generated p u) D)
    (he : CriticalCap μ u.card A) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (i : I) (s : Finset ℤ),
      (s : Set ℤ) ⊆ generated p u → s.card ≤ N →
      (∑ k ∈ s, ‖∫ x, (fourier k : Wave) x ∂μ i‖ ^ 2) ≤
        (min ρ (u.card * semigroupConstant p u * A^2)+ε) * log (log N) :=
  critical_restriction μ hr hK hμ (generated_positive hp) hD (semigroupConstant_pos hp)
    (semigroup_growth hp) he hε

end
end RestrictionMoments
