module
public import CommutingLifts.CommutingLeavesSpan

/-!
# Exact integral presentation of the full three-leaf component
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommutingLeaves

open Finset
open scoped Classical

def onlyRow (n : ℕ) : Submodule ℤ Plane :=
  Submodule.span ℤ {t | ∃ i j, i+j = n ∧ t = point i j}

def projectRow (n : ℕ) : Plane →ₗ[ℤ] Plane :=
  Finsupp.lift _ ℤ (ℕ × ℕ) (fun ij =>
    if (ij.1+1)+(ij.2+1)=n then Finsupp.single ij 1 else 0)

theorem projectRow_point (n i j : ℕ) :
    projectRow n (point i j) = if i+j=n then point i j else 0 := by
  cases i with
  | zero => simp [point]
  | succ i =>
    cases j with
    | zero => simp [point]
    | succ j =>
      rw [point, projectRow, lift_basis]

theorem projectRow_diagonal (n m : ℕ) :
    projectRow n (diagonal point m) = if m=n then diagonal point m else 0 := by
  unfold diagonal
  rw [map_sum]
  split
  next h =>
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [map_nsmul, projectRow_point, ite_eq_left (by omega)]
  next h =>
    refine sum_eq_zero fun i hi => ?_
    rw [mem_range] at hi
    rw [map_nsmul, projectRow_point, ite_eq_right (by omega), smul_zero]

theorem projectRow_id {n : ℕ} {w : Plane} (h : w ∈ onlyRow n) : projectRow n w = w := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,j,rfl,rfl⟩ := hx
    rw [projectRow_point, ite_eq_left rfl]
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | smul c x _ hx => rw [map_smul, hx]

theorem project_relations (n : ℕ) :
    rowRelations ≤ (Submodule.span ℤ {diagonal point n}).comap (projectRow n) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨m,rfl⟩
  change projectRow n (diagonal point m) ∈ Submodule.span ℤ {diagonal point n}
  rw [projectRow_diagonal]
  split
  next h => subst m; exact Submodule.subset_span rfl
  next => exact Submodule.zero_mem _

theorem row_relations_iff {w : Plane} {n : ℕ} (h : w ∈ onlyRow n) :
    rowRelations.mkQ w = 0 ↔ ∃ k : ℤ, k • diagonal point n = w := by
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, ← Submodule.mem_span_singleton]
  constructor
  · intro hw
    have hs : projectRow n w ∈ Submodule.span ℤ {diagonal point n} := project_relations n hw
    rwa [projectRow_id h] at hs
  · intro hw
    apply Submodule.span_mono (show {diagonal point n} ⊆ Set.range (diagonal point) from
      Set.singleton_subset_iff.mpr ⟨n,rfl⟩) hw

theorem rowSpan_eq (n : ℕ) : (onlyRow n).map rowRelations.mkQ = rowSpan n := by
  rw [onlyRow, Submodule.map_span]
  unfold rowSpan
  congr 1
  ext v
  constructor
  · rintro ⟨_,⟨i,j,h,rfl⟩,rfl⟩
    exact ⟨i,j,h,rfl⟩
  · rintro ⟨i,j,h,rfl⟩
    exact ⟨point i j, ⟨i,j,h,rfl⟩,rfl⟩

def realizePlane : Plane →ₗ[ℤ] Killing Hub := inclusion.comp rowRelations.mkQ

theorem span_onto (n : ℕ) : (onlyRow n).map realizePlane = component n := by
  rw [realizePlane, Submodule.map_comp, rowSpan_eq, full_component]

theorem exactly_one_relation {w : Plane} {n : ℕ} (h : w ∈ onlyRow n) :
    realizePlane w = 0 ↔ ∃ k : ℤ, k • diagonal point n = w := by
  rw [← row_relations_iff h, realizePlane, LinearMap.comp_apply]
  exact map_eq_zero_iff _ inclusion_injective

theorem pd_entry {n i j : ℕ} (h : i+1+(j+1) = n) :
    diagonal point n (i,j) = (n.choose (i+1) : ℤ) := by
  unfold diagonal
  rw [_root_.sum_apply, sum_eq_single_of_mem (i+1) (mem_range.mpr (by omega))]
  · rw [show n-(i+1) = j+1 by omega, point, _root_.smul_apply, Finsupp.single_eq_same]
    simp
  · intro k _ hk
    rw [_root_.smul_apply]
    cases k with
    | zero => simp [point]
    | succ k =>
      cases e : n-(k+1) with
      | zero => simp [point]
      | succ u => simp [point, show ¬ i=k by omega]

theorem content (n : ℕ) (h : 1 < n) :
    (Icc 1 (n-1)).gcd n.choose = if IsPrimePow n then n.minFac else 1 := by
  split
  next hpp => exact Choose.gcd_choose_eq_minFac_of_isPrimePow hpp
  next hpp => exact Choose.gcd_choose_eq_one_of_not_isPrimePow h hpp

end CommutingLeaves

end
end CommutingLifts
