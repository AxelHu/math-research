import MobiusOverlaps.PowerRefinement

/-! Sum the split estimates over the restricted maps. Equal-scale
pieces are encoded by a single weight for each restriction. -/

noncomputable section
open Real Filter Topology
namespace MobiusOverlaps.Small

structure Fibres (X Y : Type*) (N : ℕ) where
  maps : Y → Finset X
  p : X → ℝ
  ne : ∀ y, (maps y).Nonempty
  positive : ∀ y, ∀ x ∈ maps y, 0 < p x
  size : ∀ y, (maps y).card ≤ N

namespace Fibres

variable {X Y : Type*} [Fintype Y] {N : ℕ} (F : Fibres X Y N)

def grouped (y : Y) := ∑ x ∈ F.maps y, F.p x

def coarse := ∑ y, info (F.grouped y)

def fine := ∑ y, ∑ x ∈ F.maps y, info (F.p x)

theorem entropy (prob : ∑ y, F.grouped y = 1) :
    F.coarse ≤ F.fine ∧ F.fine ≤ F.coarse + log N := by
  have e (y : Y) := info_refine (F.ne y) (F.positive y) (F.size y)
  refine ⟨Finset.sum_le_sum (fun y _ => (e y).1),?_⟩
  have h := Finset.sum_le_sum (s := Finset.univ) (fun y _ => (e y).2)
  rw [Finset.sum_add_distrib,←Finset.sum_mul] at h
  unfold grouped at prob
  rw [prob,one_mul] at h
  exact h

def coarseSum (r : ℝ) (w : Y → ℝ) := ∑ y, (F.grouped y)^r * w y

def fineSum (r : ℝ) (w : Y → ℝ) := ∑ y, ∑ x ∈ F.maps y, (F.p x)^r * w y

theorem weighted {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) {w : Y → ℝ} (hw : ∀ y, 0 ≤ w y) :
    F.coarseSum r w ≤ F.fineSum r w ∧ F.fineSum r w ≤ (N:ℝ)^(1-r) * F.coarseSum r w := by
  have e (y : Y) := power_refine (F.ne y) (F.positive y) (F.size y) hr hr'
  constructor
  · refine Finset.sum_le_sum fun y _ => ?_
    rw [←Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (e y).1 (hw y)
  · rw [coarseSum,Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [←Finset.sum_mul,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (e y).2 (hw y)

end Fibres
end MobiusOverlaps.Small
