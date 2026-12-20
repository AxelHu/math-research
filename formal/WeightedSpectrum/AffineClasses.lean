import WeightedSpectrum.AffineLaw

/-! Grouping the stopped words by the two counts. The entropy
estimate will only reveal this polynomial-size label. -/

noncomputable section
namespace WeightedSpectrum.Affine
open Finset MeasureTheory

def counts (w : Word) : ℕ × ℕ := (highs w, lows w)

namespace System
variable (S : System)

def groups (t : ℕ) : Finset (ℕ × ℕ) := (S.stops (2*t) (2^t)).image counts

def leaves (t : ℕ) (i : ℕ × ℕ) : Finset Word :=
  (S.stops (2*t) (2^t)).filter fun w => counts w = i

def groupMass (α : ℝ) (t : ℕ) (i : ℕ × ℕ) :=
  ∑ w ∈ S.leaves t i, S.weight α (1-α) w

def cellMass (μ : Measure ℝ) (α : ℝ) (t : ℕ) (i : ℕ × ℕ) (j : ℕ) :=
  ∑ w ∈ S.leaves t i, S.weight α (1-α) w * μ.real (S.act w ⁻¹' cell (2^t) j)

theorem counts_bounds {t : ℕ} {i : ℕ × ℕ} (hi : i ∈ S.groups t) :
    i.1 ≤ 2*t ∧ i.2 ≤ 2*t ∧
    (2 : ℝ)^t * S.ratio i.1 i.2 ≤ 1 ∧
    1 ≤ (S.b * (2 : ℝ)^t) * S.ratio i.1 i.2 := by
  obtain ⟨w, hw, rfl⟩ := mem_image.mp hi
  have hn := (S.stops_valid hw).2
  have hc := counts_length w
  refine ⟨?_, ?_, S.dyadic_stops t hw⟩ <;> simp only [counts] <;> omega

theorem groups_card (t : ℕ) : (S.groups t).card ≤ (2*t+1)^2 := by
  have h : S.groups t ⊆ range (2*t+1) ×ˢ range (2*t+1) := by
    intro i hi
    obtain ⟨ha, hb, _⟩ := S.counts_bounds hi
    exact mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩
  simpa only [card_product, card_range, sq] using card_le_card h

theorem cellMass_nonneg {α : ℝ} (hα : 0 ≤ α) (hβ : α ≤ 1)
    (μ : Measure ℝ) (t : ℕ) (i : ℕ × ℕ) (j : ℕ) :
    0 ≤ S.cellMass μ α t i j :=
  sum_nonneg fun w _ => mul_nonneg (S.weight_nonneg hα (sub_nonneg.mpr hβ) w)
    measureReal_nonneg

theorem cellMass_sum_le {α : ℝ} (hα : 0 ≤ α) (hβ : α ≤ 1)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℕ) (i : ℕ × ℕ) (C : Finset ℕ) :
    ∑ j ∈ C, S.cellMass μ α t i j ≤ S.groupMass α t i := by
  rw [groupMass]
  unfold cellMass
  rw [sum_comm]
  refine sum_le_sum fun w _ => ?_
  rw [← mul_sum]
  exact mul_le_of_le_one_right (S.weight_nonneg hα (sub_nonneg.mpr hβ) w)
    (S.cell_sum_le μ _ w C)

theorem groupMass_nonneg {α : ℝ} (hα : 0 ≤ α) (hβ : α ≤ 1)
    (t : ℕ) (i : ℕ × ℕ) : 0 ≤ S.groupMass α t i :=
  sum_nonneg fun w _ => S.weight_nonneg hα (sub_nonneg.mpr hβ) w

theorem tilted_class {α : ℝ} (hα : 0 ≤ α) (hβ : α ≤ 1) (test : S.UpperTest α)
    (t : ℕ) (i : ℕ × ℕ) :
    S.budget i.1 i.2 ^ 16 * S.ratio i.1 i.2 ^ 11 * S.groupMass α t i ≤ 1 := by
  obtain ⟨hu, hv⟩ := S.tilts_nonneg hα hβ
  calc
    _ = ∑ w ∈ S.leaves t i, S.weight (S.tiltHigh α) (S.tiltLow α) w := by
      rw [groupMass, mul_sum]
      refine sum_congr rfl fun w hw => ?_
      have he := (mem_filter.mp hw).2
      rw [← he, S.tilt_identity]
      rfl
    _ ≤ ∑ w ∈ S.stops (2*t) (2^t), S.weight (S.tiltHigh α) (S.tiltLow α) w :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun w _ _ => S.weight_nonneg hu hv w
    _ ≤ 1 := S.stops_weight hu hv test _ _

variable {S} {α : ℝ} {μ : Measure ℝ}

theorem Stationary.group_sum (h : S.Stationary α μ) (t j : ℕ) :
    μ.real (cell (2^t) j) = ∑ i ∈ S.groups t, S.cellMass μ α t i j := by
  rw [h.expand (2*t) (2^t) (measurable_cell _ j)]
  exact (sum_fiberwise_of_maps_to
    (show ∀ w ∈ S.stops (2*t) (2^t), counts w ∈ S.groups t from
      fun _ hw => mem_image_of_mem _ hw)
    (fun w => S.weight α (1-α) w * μ.real (S.act w ⁻¹' cell (2^t) j))).symm

theorem Stationary.cellMass_zero [IsProbabilityMeasure μ] (h : S.Stationary α μ)
    {t j : ℕ} {i : ℕ × ℕ} (hj : j ∉ S.cells (2^t) i.1 i.2) :
    S.cellMass μ α t i j = 0 := by
  refine sum_eq_zero fun w hw => ?_
  obtain ⟨hw', he⟩ := mem_filter.mp hw
  rw [← he] at hj
  exact mul_eq_zero_of_right _ (h.support (by positivity) (S.stops_valid hw').1 hj)

end System
end WeightedSpectrum.Affine
