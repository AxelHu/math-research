import EntropySubgroups.Residue.Basic

/-!
# Entropy continuity and the zero-scale limit

On a bounded range of positive scales, the kernel at the upper endpoint
dominates every summand. This also handles the one-sided limit at zero,
where the limiting law has zero masses away from the zero residue.
-/

noncomputable section

open Finset Filter Real
open scoped Topology
open EntropyIncrements.Gauss

namespace EntropySubgroups.Residue

open Theta

private theorem kernel_at_zero (z : ℤ) :
    Tendsto (fun s => kernel s z) (𝓝[>] 0) (𝓝 (if z = 0 then 1 else 0)) := by
  by_cases hz : z = 0
  · simp [hz]
  rw [if_neg hz]
  have hz' : (z : ℝ) ≠ 0 := by exact_mod_cast hz
  have hi : Tendsto (fun s : ℝ => s⁻¹ ^ 2) (𝓝[>] 0) atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_inv_nhdsGT_zero
  have ht := hi.const_mul_atTop (by positivity : 0 < (z : ℝ)^2 / 2)
  refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).congr' (Eventually.of_forall fun s => ?_)
  change exp (-((z : ℝ)^2 / 2 * s⁻¹ ^ 2)) = kernel s z
  unfold kernel
  congr 1
  ring

variable (p : ℕ)

private theorem mass_limit {l : Filter ℝ} {r : ℝ} {K : ℤ → ℝ}
    (hr : 0 < r) (hb : ∀ᶠ s in l, 0 < s ∧ s ≤ r)
    (hk : ∀ z, Tendsto (fun s => kernel s z) l (𝓝 (K z)))
    (hne : (∑' z, K z) ≠ 0) (a : ZMod p) :
    Tendsto (fun s => mass p s a) l
      (𝓝 (∑' z : ℤ, if (z : ZMod p) = a then K z / (∑' y, K y) else 0)) := by
  have hZ : Tendsto partition l (𝓝 (∑' z, K z)) := by
    refine tendsto_tsum_of_dominated_convergence (f := kernel) (kernel_summable hr) hk ?_
    filter_upwards [hb] with s hs
    intro z
    rw [Real.norm_of_nonneg (kernel_pos s z).le]
    exact kernel_mono hs.1 hs.2 z
  refine tendsto_tsum_of_dominated_convergence
    (f := fun s (z : ℤ) => if (z : ZMod p) = a then law s z else 0)
    (kernel_summable hr) ?_ ?_
  · intro z
    by_cases he : (z : ZMod p) = a
    · simp only [if_pos he]
      exact (hk z).div hZ hne
    · simp only [if_neg he]
      exact tendsto_const_nhds
  · filter_upwards [hb] with s hs
    intro z
    by_cases he : (z : ZMod p) = a
    · rw [if_pos he, Real.norm_of_nonneg (law_pos hs.1 z).le]
      exact (div_le_self (kernel_pos s z).le (one_le_partition hs.1)).trans
        (kernel_mono hs.1 hs.2 z)
    · rw [if_neg he, norm_zero]
      exact (kernel_pos r z).le

theorem mass_continuousAt (a : ZMod p) {s : ℝ} (hs : 0 < s) :
    ContinuousAt (fun t => mass p t a) s := by
  have hb : ∀ᶠ t in 𝓝 s, 0 < t ∧ t ≤ s+1 := by
    filter_upwards [Ioo_mem_nhds hs (show s < s+1 by linarith)] with t ht
    exact ⟨ht.1, ht.2.le⟩
  have hk (z : ℤ) : ContinuousAt (fun t => kernel t z) s := by
    unfold kernel
    fun_prop (disch := positivity)
  exact mass_limit p (K := kernel s) (by positivity : 0 < s+1) hb hk (partition_pos hs).ne' a

theorem mass_zero (a : ZMod p) :
    Tendsto (fun s => mass p s a) (𝓝[>] 0) (𝓝 (if (0 : ZMod p) = a then 1 else 0)) := by
  let K : ℤ → ℝ := fun z => if z = 0 then 1 else 0
  have hk : (∑' z, K z) = 1 := by simp [K]
  have hb : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t h₁ h₂
    exact ⟨h₁, le_of_lt h₂⟩
  have ht := mass_limit p (K := K) zero_lt_one hb kernel_at_zero (by rw [hk]; norm_num) a
  rw [hk, tsum_eq_single 0] at ht
  · simpa only [Int.cast_zero, K, if_true, div_one] using ht
  · intro z hz
    simp [K,hz]

variable [NeZero p]

private theorem h_limit {l : Filter ℝ} {w : ZMod p → ℝ}
    (hw : ∀ a, Tendsto (fun s => mass p s a) l (𝓝 (w a))) :
    Tendsto (h p) l (𝓝 (Section.H w)) := by
  refine tendsto_finset_sum (f := fun a s => mass p s a * (-log (mass p s a))) univ ?_
  intro a _
  simpa only [Function.comp_def, mul_neg] using
    ((Real.continuous_mul_log.tendsto (w a)).comp (hw a)).neg

theorem h_continuousOn : ContinuousOn (h p) (Set.Ioi 0) := by
  intro s hs
  have h₁ : ContinuousAt (h p) s :=
    h_limit p (w := mass p s) (fun a => mass_continuousAt p a hs)
  exact h₁.continuousWithinAt

theorem h_zero : Tendsto (h p) (𝓝[>] 0) (𝓝 0) := by
  let w : ZMod p → ℝ := fun a => if 0 = a then 1 else 0
  have h₀ : Section.H w = 0 := by
    refine sum_eq_zero fun a _ => ?_
    by_cases ha : 0 = a <;> simp [w,ha]
  simpa only [h₀] using h_limit p (w := w) (mass_zero p)

end EntropySubgroups.Residue
