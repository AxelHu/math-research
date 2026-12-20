import PowerRecovery.Mixtures

/-! Every finite input in the lower bounds is an actual probability
density on the unit interval in the uniform coordinate y. -/

noncomputable section
namespace PowerRecovery

open Finset

theorem component_nonneg (m : ℕ) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ component m y :=
  mul_nonneg (div_nonneg (param_pos _).le (Nat.cast_nonneg _))
    (sub_nonneg.mpr (pow_le_one₀ hy.1 hy.2))

theorem IsMix.nonneg {f : ℝ → ℝ} (hf : IsMix f) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ f y := by
  obtain ⟨_,_,_,_,_,hq,hp,_,rfl⟩ := hf
  exact add_nonneg (mul_nonneg hq (component_nonneg _ hy))
    (sum_nonneg fun i _ => mul_nonneg (hp i) (component_nonneg _ hy))

theorem IsMix.integral {f : ℝ → ℝ} (hf : IsMix f) :
    (∫ y in (0 : ℝ)..1, f y) = 1 := by
  obtain ⟨k,v,m,q,p,_,_,hs,rfl⟩ := hf
  have h := blend_response v m q p le_rfl
  have he (j : ℕ) : response (param j) 0 = 1 := by
    simp [response, (param_pos j).ne']
  simpa [moment,he,hs] using h

end PowerRecovery
