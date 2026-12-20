import WeightedSpectrum.FourLaw

/-! Grouping the stopped words by the two record counters. The entropy
estimate will only reveal this polynomial-size label. -/

noncomputable section
namespace WeightedSpectrum.Four
open Finset MeasureTheory

open Affine.System (cell measurable_cell)

namespace System
variable (S : System)

def groups (t : ℕ) : Finset (ℕ × ℕ) := (S.stops (S.depth*t) (2^t)).image S.group

def leaves (t : ℕ) (i : ℕ × ℕ) : Finset Word :=
  (S.stops (S.depth*t) (2^t)).filter fun w => S.group w = i

def groupMass (p : Law) (t : ℕ) (i : ℕ × ℕ) :=
  ∑ w ∈ S.leaves t i, weight p.prob w

def cellMass (μ : Measure ℝ) (p : Law) (t : ℕ) (i : ℕ × ℕ) (j : ℕ) :=
  ∑ w ∈ S.leaves t i, weight p.prob w * μ.real (S.act w ⁻¹' cell (2^t) j)

def extent : ℕ := S.depth*S.k

theorem groups_card (t : ℕ) : (S.groups t).card ≤ (S.extent*t+1)^2 := by
  have h : S.groups t ⊆ range (S.extent*t+1) ×ˢ range (S.extent*t+1) := by
    intro i hi
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hi
    have hn := S.stops_length hw
    have hle : w.length ≤ w.length*S.k := Nat.le_mul_of_pos_right _ S.k_pos
    have hgt : w.length*S.k ≤ S.extent*t := by
      unfold extent
      rw [mul_right_comm S.depth]
      exact Nat.mul_le_mul_right _ hn
    obtain ⟨ha,hb⟩ := S.group_bound w
    exact mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩
  simpa only [card_product, card_range, sq] using card_le_card h

theorem cellMass_nonneg (p : Law)
    (μ : Measure ℝ) (t : ℕ) (i : ℕ × ℕ) (j : ℕ) :
    0 ≤ S.cellMass μ p t i j :=
  sum_nonneg fun w _ => mul_nonneg ((weight_pos p.pos w).le)
    measureReal_nonneg

theorem cellMass_sum_le (p : Law)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℕ) (i : ℕ × ℕ) (C : Finset ℕ) :
    ∑ j ∈ C, S.cellMass μ p t i j ≤ S.groupMass p t i := by
  rw [groupMass]
  unfold cellMass
  rw [sum_comm]
  refine sum_le_sum fun w _ => ?_
  rw [← mul_sum]
  exact mul_le_of_le_one_right ((weight_pos p.pos w).le)
    (S.cell_sum_le μ _ w C)

theorem groupMass_nonneg (p : Law)
    (t : ℕ) (i : ℕ × ℕ) : 0 ≤ S.groupMass p t i :=
  sum_nonneg fun w _ => (weight_pos p.pos w).le

variable {S} {p : Law} {μ : Measure ℝ}

theorem Stationary.group_sum (h : S.Stationary p μ) (t j : ℕ) :
    μ.real (cell (2^t) j) = ∑ i ∈ S.groups t, S.cellMass μ p t i j := by
  rw [h.expand (S.depth*t) (2^t) (measurable_cell _ j)]
  exact (sum_fiberwise_of_maps_to
    (show ∀ w ∈ S.stops (S.depth*t) (2^t), S.group w ∈ S.groups t from
      fun _ hw => mem_image_of_mem _ hw)
    (fun w => weight p.prob w * μ.real (S.act w ⁻¹' cell (2^t) j))).symm

theorem Stationary.cellMass_zero [IsProbabilityMeasure μ] (h : S.Stationary p μ)
    {t j : ℕ} {i : ℕ × ℕ} {C : Costs S} (hj : j ∉ C.cells (2^t) i) :
    S.cellMass μ p t i j = 0 := by
  refine sum_eq_zero fun w hw => ?_
  obtain ⟨hw', he⟩ := mem_filter.mp hw
  rw [← he] at hj
  exact mul_eq_zero_of_right _ (h.support (by positivity) hj)

end System
end WeightedSpectrum.Four
