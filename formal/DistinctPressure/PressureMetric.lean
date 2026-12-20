import DistinctPressure.PressureStop
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.MetricSpace.CoveringNumbers

/-! Metric consequences of negative pressure. Invariant sets of diameter
at most one have a uniform bound for the internal covering numbers.
The Hausdorff dimension estimate uses Mathlib's actual measure and dimH. -/

noncomputable section
namespace DistinctPressure.Pressure.System
open Finset Filter Metric MeasureTheory MeasureTheory.Measure
open scoped Classical Pointwise Topology ENNReal NNReal

variable {α X : Type*} [Monoid α] [MetricSpace X] [MulAction α X]

structure Realizes (S : System α) (K : Set X) : Prop where
  back : S.Preimages K
  forward : ∀ a ∈ S.letters, ∀ y ∈ K, a • y ∈ K
  unit : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ 1
  lip : ∀ n, ∀ g ∈ S.maps n, ∀ x ∈ K, ∀ y ∈ K,
    dist (g • x) (g • y) ≤ S.scale g * dist x y

namespace Realizes
variable {S : System α} {K : Set X} (h : S.Realizes K)
include h

theorem image_mem {n : ℕ} {g : α} (hg : g ∈ S.maps n) {y : X} (hy : y ∈ K) :
    g • y ∈ K := by
  induction n generalizing g y with
  | zero =>
    have he : g = 1 := mem_one.mp (by simpa only [maps, pow_zero] using hg)
    simpa [he] using hy
  | succ n ih =>
    rw [maps_add] at hg
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul.mp hg
    rw [mul_smul]
    exact ih ha (h.forward b (by simpa [maps] using hb) _ hy)

theorem dist_image {n : ℕ} {g : α} (hg : g ∈ S.maps n)
    {x y : X} (hx : x ∈ K) (hy : y ∈ K) :
    dist (g • x) (g • y) ≤ S.scale g :=
  (h.lip n g hg x hx y hy).trans (mul_le_of_le_one_right (S.scale_pos hg).le (h.unit x hx y hy))

theorem cylinder_diam {n : ℕ} {g : α} (hg : g ∈ S.maps n) :
    ediam ((fun x => g • x) '' K) ≤ ENNReal.ofReal (S.scale g) := by
  apply ediam_le
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal (h.dist_image hg hx hy)

theorem level_cost {s : ℝ} (hs : 0 ≤ s) (n : ℕ) :
    (∑ g : ↥(S.maps n), ediam ((fun x => g.val • x) '' K) ^ s)
      ≤ ENNReal.ofReal (S.Z s n) := by
  calc
    _ ≤ ∑ g : ↥(S.maps n), ENNReal.ofReal (S.scale g.val ^ s) := by
      refine sum_le_sum ?_
      intro g _
      rw [← ENNReal.ofReal_rpow_of_nonneg (S.scale_pos g.property).le hs]
      exact ENNReal.rpow_le_rpow (h.cylinder_diam g.property) hs
    _ = _ := by
      rw [Finset.sum_coe_sort (S.maps n) (fun g => ENNReal.ofReal (S.scale g ^ s)), Z, part]
      exact (ENNReal.ofReal_sum_of_nonneg
        (fun _ hx => Real.rpow_nonneg (S.scale_pos hx).le s)).symm

theorem hausdorff_zero [MeasurableSpace X] [BorelSpace X] {s : ℝ}
    (hs : 0 ≤ s) (hz : Summable (S.Z s)) : μH[s] K = 0 := by
  let pieces := fun n (g : ↥(S.maps n)) => (fun x => g.val • x) '' K
  let r := fun n : ℕ => ENNReal.ofReal (S.hi ^ n)
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal
      (tendsto_pow_atTop_nhds_zero_of_lt_one S.hi_pos.le S.hi_lt)
  have hd : ∀ᶠ n in atTop, ∀ g : ↥(S.maps n), ediam (pieces n g) ≤ r n := by
    filter_upwards with n g
    exact (h.cylinder_diam g.property).trans
      (ENNReal.ofReal_le_ofReal (S.scale_bounds g.property).2)
  have hc : ∀ᶠ n in atTop, K ⊆ ⋃ g, pieces n g := by
    filter_upwards with n z hz'
    obtain ⟨g, hg, y, hy, he⟩ := S.fixed_cover h.back n hz'
    exact Set.mem_iUnion.mpr ⟨⟨g, hg⟩, y, hy, he⟩
  have hlim : Tendsto (fun n => ENNReal.ofReal (S.Z s n)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hz.tendsto_atTop_zero
  apply le_antisymm _ bot_le
  exact (hausdorffMeasure_le_liminf_sum s K r hr pieces hd hc).trans
    ((liminf_le_liminf (Eventually.of_forall (fun n => h.level_cost hs n))).trans_eq
      hlim.liminf_eq)

theorem dimension_upper {s₀ : ℝ} (h0 : 0 ≤ s₀) (hroot : S.pressure s₀ = 0) :
    dimH K ≤ ENNReal.ofReal s₀ := by
  borelize X
  apply dimH_le
  intro s htop
  rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff h0]
  by_contra! hs
  have hz := h.hausdorff_zero s.coe_nonneg (S.Z_summable_above h0 hroot hs)
  exact ENNReal.zero_ne_top (hz.symm.trans htop)

/-- For each small radius r, an internal cover has at most
card(letters) times the pressure series divided by r^s centers. -/
theorem covering_bound {s₀ s : ℝ} (h0 : 0 ≤ s₀) (hroot : S.pressure s₀ = 0)
    (hs : s₀ < s) (hne : K.Nonempty) {r : ℝ≥0} (hr : 0 < (r : ℝ)) (hr1 : (r : ℝ) < 1) :
    ∃ k : ℕ, coveringNumber r K ≤ ↑k ∧
      (k : ℝ) * (r : ℝ) ^ s ≤ S.letters.card * ∑' n, S.Z s n := by
  obtain ⟨N, hN⟩ := S.depth_exists hr
  obtain ⟨a, ha⟩ := hne
  let C := (S.stopped r N).image (fun g => g • a)
  have hsub : (C : Set X) ⊆ K := by
    intro x hx
    obtain ⟨g, hg, rfl⟩ := mem_image.mp hx
    obtain ⟨⟨n, hn⟩, _⟩ := S.stopped_member hg
    exact h.image_mem hn ha
  have hcov : IsCover r K (C : Set X) := by
    intro z hz
    obtain ⟨g, hg, y, hy, rfl⟩ := S.stopped_cover h.back hr1 hN hz
    obtain ⟨⟨n, hn⟩, hu⟩ := S.stopped_member hg
    refine ⟨g • a, mem_image.mpr ⟨g, hg, rfl⟩, ?_⟩
    change edist (g • y) (g • a) ≤ (r : ℝ≥0∞)
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal ((h.dist_image hn hy ha).trans hu)
  refine ⟨(S.stopped r N).card, ?_,
    S.stopped_cost (h0.trans hs.le) hr.le (S.Z_summable_above h0 hroot hs) N⟩
  have hc := hcov.coveringNumber_le_encard hsub
  rw [Set.encard_coe_eq_coe_finsetCard] at hc
  exact hc.trans (ENat.coe_le_coe.mpr card_image_le)

end Realizes
end DistinctPressure.Pressure.System
