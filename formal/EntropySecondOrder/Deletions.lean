import EntropySecondOrder.UniformLower

/-!
# The uniform lower example

The width s equals sqrt(2π) times the standard scale parameter σ.
Both the entropy threshold and the error threshold below hold throughout
a common tail of widths for every positive integer n.
-/

noncomputable section

open MeasureTheory Real Finset Filter
open scoped Topology

namespace EntropySecondOrder.Example
open EntropyIncrements EntropyIncrements.Gauss

open Sparse

theorem admissible {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 < s) :
    (∀ (i : Index n) a, 0 < masses (rate hn) s i a) ∧
    (∀ i : Index n, HasSum (masses (rate hn) s i) 1) ∧
    (∀ i : Index n, Summable (fun a =>
      masses (rate hn) s i a * (-log (masses (rate hn) s i a)))) ∧
    (∀ i : Index n, (univ.erase i).Nonempty) ∧
    (∀ i : Index n, (∑ j : Index n, if i ∈ univ.erase j then 1/(n:ℝ) else 0) = 1) ∧
    (∑ _j : Index n, 1/(n:ℝ)) = 1 + 1/(n:ℝ) :=
  ⟨masses_pos _ hs,masses_total _ hs,masses_finite _ hs,
    nonempty_block hn,packing hn,deletion_weight hn⟩

theorem lower_tail (A : ℝ) {d : ℝ} (hd : d < floorValue) :
    ∀ᶠ s : ℝ in atTop, 0 < s ∧ ∀ (n : ℕ) (hn : 0 < n),
      A < fullEntropy (rate hn) s n ∧ d < n * deficit (rate hn) s n := by
  have hu : Tendsto (fun s : ℝ => (√s)⁻¹) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp tendsto_sqrt_atTop,?_⟩
    filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
    exact inv_pos.mpr (sqrt_pos.mpr hs)
  have h₁ : ∀ᶠ u : ℝ in 𝓝[>] 0, u < 1 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  filter_upwards [eventually_gt_atTop (exp A+1), hu.eventually h₁,
    (lower_limit.comp hu).eventually (lt_mem_nhds hd)] with s hs ht hv
  have hs' : 0 < s := (show 0 < exp A + 1 by positivity).trans hs
  refine ⟨hs',fun n hn => ⟨?_,?_⟩⟩
  · have he : exp A < partition s := (lt_sub_iff_add_lt.mpr hs).trans_le (partition_bounds hs').1
    rw [fullEntropy,full]
    exact (lt_log_iff_exp_lt (partition_pos hs')).mpr he |>.trans_le
      ((law (rate hn) n).ent_lower hs' _)
  · have hb := uniform_lower (inv_pos.mpr (sqrt_pos.mpr hs')) ht hn
    rw [width,inv_pow,one_div,inv_inv,sq_sqrt hs'.le] at hb
    exact lt_of_lt_of_le hv hb

/-- The scaled deficit exceeds one simultaneously for all n. -/
theorem sharp_order (A : ℝ) :
    ∃ s : ℝ, 0 < s ∧ ∀ (n : ℕ) (hn : 0 < n),
      A < fullEntropy (rate hn) s n ∧ 1 < n * deficit (rate hn) s n :=
  (lower_tail A floor_gt_one).exists

end EntropySecondOrder.Example
