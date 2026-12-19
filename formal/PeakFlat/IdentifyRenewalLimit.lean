import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! The geometric block bound determines the same limiting constant
on every subsequence tending to infinity. The selected peak
subsequence therefore identifies it without a further estimate. -/
noncomputable section
namespace PeakFlat.IdentifyRenewalLimit
open Filter Topology
variable {E K : Type*} [NormedAddCommGroup E]

private theorem div_clock_tendsto (D : ℕ) (hD : 0<D) :
    Tendsto (fun n : ℕ=>n/D) atTop atTop := by
  apply tendsto_atTop.mpr
  intro n
  exact (eventually_ge_atTop (n*D)).mono
    (fun m h=>(Nat.le_div_iff_mul_le hD).mpr h)

theorem geometric_block_limit (f : ℕ→E) (z : E) (D : ℕ) (hD : 0<D)
    {B σ : ℝ} (hσ : 0≤σ) (hσ₁ : σ<1)
    (h : ∀ n,‖f n-z‖≤B*σ^(n/D)) :
    Tendsto f atTop (𝓝 z) := by
  have H := ((tendsto_pow_atTop_nhds_zero_of_lt_one hσ hσ₁).comp (div_clock_tendsto D hD)).const_mul B
  rw [mul_zero] at H
  have h0 : Tendsto (fun n=>‖f n-z‖) atTop (𝓝 0) :=
    squeeze_zero (fun _=>norm_nonneg _) h H
  have h' : Tendsto (fun n=>f n-z) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr h0
  simpa only [sub_add_cancel,zero_add] using h'.add_const z

theorem identify_common_geometric_limit (f : ℕ→K→E) (z target : E) (D : ℕ) (hD : 0<D)
    {B σ : ℝ} (hσ : 0≤σ) (hσ₁ : σ<1)
    (h : ∀ n k,‖f n k-z‖≤B*σ^(n/D))
    (k : K) (u : ℕ→ℕ) (hu : Tendsto u atTop atTop)
    (hPeak : Tendsto (fun n=>f (u n) k) atTop (𝓝 target)) :
    z=target ∧ (∀ n k,‖f n k-target‖≤B*σ^(n/D)) := by
  have H : Tendsto (fun n=>f n k) atTop (𝓝 z) :=
    geometric_block_limit (f · k) z D hD hσ hσ₁ (h · k)
  have e := tendsto_nhds_unique (H.comp hu) hPeak
  exact ⟨e,by simpa only [←e] using h⟩

#print axioms identify_common_geometric_limit
end PeakFlat.IdentifyRenewalLimit
