import DistinctPressure.PressureBox
import Mathlib.Topology.UnitInterval

/-! The cap at one in the upper box estimate, by an explicit grid of
spacing r/2. Its centers may lie outside the set, so we convert to
internal covers using Mathlib's factor of two. -/

noncomputable section
namespace DistinctPressure.Pressure.Covers
open Metric Finset
open scoped Classical ENNReal NNReal

theorem unit_grid {A : Set ℝ} (hA : A ⊆ unitInterval) (r : ℝ≥0) (hr : 0 < (r : ℝ)) :
    externalCoveringNumber r A ≤ ↑(⌊1 / (r : ℝ)⌋₊ + 1) := by
  let k := ⌊1 / (r : ℝ)⌋₊ + 1
  let G := (Finset.range k).image (fun i : ℕ => (i : ℝ) * r)
  have hc : IsCover r A (G : Set ℝ) := by
    intro x hx
    obtain ⟨hx0, hx1⟩ := hA hx
    let j := ⌊x / (r : ℝ)⌋₊
    have hj : j < k :=
      Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right hx1 hr.le))
    have hl : (j : ℝ) * r ≤ x :=
      (le_div_iff₀ hr).mp (Nat.floor_le (div_nonneg hx0 hr.le))
    have hu : x < ((j : ℝ) + 1) * r :=
      (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one _)
    refine ⟨(j : ℝ) * r, mem_image.mpr ⟨j, mem_range.mpr hj, rfl⟩, ?_⟩
    change edist x ((j : ℝ) * r) ≤ ↑r
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr hl)]
    exact ENNReal.ofReal_le_ofReal (by linarith only [hu])
  have hcard : G.card ≤ k := Finset.card_image_le.trans_eq (Finset.card_range k)
  refine hc.externalCoveringNumber_le_encard.trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard]
  exact ENat.coe_le_coe.mpr hcard

theorem unit_uniform {A : Set ℝ} (hA : A ⊆ unitInterval) : Uniform A 1 := by
  refine ⟨3, fun r hr hr' => ?_⟩
  let δ : ℝ≥0 := r / 2
  have hδ : (δ : ℝ) = (r : ℝ) / 2 := by simp [δ]
  have hp : 0 < (δ : ℝ) := by rw [hδ]; positivity
  have he : (2 : ℝ≥0) * δ = r := by
    apply NNReal.eq
    simp only [NNReal.coe_mul, hδ, NNReal.coe_ofNat]
    ring
  have hc := coveringNumber_two_mul_le_externalCoveringNumber δ A
  rw [he] at hc
  refine ⟨⌊1 / (δ : ℝ)⌋₊ + 1, hc.trans (unit_grid hA δ hp), ?_⟩
  have hfloor := (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg zero_le_one hp.le))
  rw [Real.rpow_one, Nat.cast_add, Nat.cast_one]
  rw [hδ] at hfloor ⊢
  linarith only [hfloor, hr']

theorem upper_le_one {A : Set ℝ} (hA : A ⊆ unitInterval) : upperBox A ≤ 1 := by
  simpa only [ENNReal.ofReal_one] using upper_le A zero_le_one (unit_uniform hA)

end DistinctPressure.Pressure.Covers
