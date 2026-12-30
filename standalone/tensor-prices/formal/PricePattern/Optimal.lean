module

public import PricePattern.Bound
public import PricePattern.Rates

/-! Asymptotic transfer and simultaneous control of intermediate scales. -/

@[expose] public section
noncomputable section
namespace PhasePrices

open Real Filter Topology Set

namespace Pattern




theorem transfer {m : ℕ} (hm : 1 < m) {D c : ℝ} {y b : ℕ → ℝ}
    (best : Tendsto (fun n => b n / n) atTop (𝓝 c))
    (upper : ∀ᶠ n in atTop, y n ≤ n * c)
    (bound : ∀ᶠ n in atTop, copies m n * b (block m n) ≤ y n + addr m n * D) :
    Tendsto (fun n => y n / n) atTop (𝓝 c) := by
  have ht := ((payload_rate hm).mul (best.comp (block_grows hm))).sub
    ((addr_rate hm).mul_const D)
  rw [one_mul,zero_mul,sub_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0,bound,
      (block_grows hm).eventually (eventually_gt_atTop 0)] with n hn hb hd
    change (copies m n : ℝ) * block m n / n * (b (block m n) / block m n)
      - (addr m n : ℝ) / n * D ≤ _
    have hbn : (block m n : ℝ) ≠ 0 := by positivity
    have hnn : (0:ℝ) < n := by positivity
    calc
      _ = ((copies m n : ℝ) * b (block m n) - addr m n * D) / n := by
        field_simp
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hnn.le
  · filter_upwards [eventually_gt_atTop 0,upper] with n hn hu
    exact (div_le_iff₀' (by positivity : (0:ℝ) < n)).mpr hu

theorem squeeze_scales {ι : Type*} {c : ℝ} {a b : ℕ → ℝ}
    {p : ℕ → ι → ℝ}
    (low : Tendsto (fun n => a n / n) atTop (𝓝 c))
    (high : Tendsto (fun n => b n / n) atTop (𝓝 c))
    (sandwich : ∀ n i, a n ≤ p n i ∧ p n i ≤ b n)
    (scale : ℕ → ι) :
    Tendsto (fun n => p n (scale n) / n) atTop (𝓝 c) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le low high
    (fun n => div_le_div_of_nonneg_right (sandwich n (scale n)).1 (by positivity))
    (fun n => div_le_div_of_nonneg_right (sandwich n (scale n)).2 (by positivity))

/-- The two letters are units and stay distinct after any specialization
that is a ring homomorphism into a nontrivial residue ring. -/
theorem sixth_root {R S : Type*} [CommRing R] [CommRing S] [Nontrivial S]
    {u : R} (h : u^2 - u + 1 = 0) (f : R →+* S) :
    IsUnit u ∧ IsUnit (1-u) ∧ f u ≠ 0 ∧ f u ≠ 1 := by
  have hu : u * (1-u) = 1 := by linear_combination -h
  have hf : f u * (1-f u) = 1 := by simpa using congrArg f hu
  let z : Rˣ := ⟨u,1-u,hu,(mul_comm _ _).trans hu⟩
  refine ⟨⟨z,rfl⟩, ⟨z⁻¹,rfl⟩, ?_, ?_⟩
  · intro ha
    simp [ha] at hf
  · intro ha
    simp [ha] at hf

end Pattern
end PhasePrices
